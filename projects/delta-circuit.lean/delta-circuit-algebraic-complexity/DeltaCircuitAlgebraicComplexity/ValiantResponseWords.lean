import DeltaCircuitAlgebraicComplexity.ValiantMixedTransfer

/-! A perturbation of the first leg is tested by words on the second.
Only letters from the other summand spend any of the residual rank. -/
noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Kronecker

variable {K V : Type} [Field K] [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem delta_product_bound (A B X : EndMat V K) :
    (delta (A*B) X).rank ≤ (delta A X).rank + (delta B X).rank := by
  have eq : delta (A*B) X = delta A X * B + A * delta B X := by
    simp only [delta, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [eq]
  exact (rank_plus _ _).trans (Nat.add_le_add (rank_mul_le_left _ _) (rank_mul_le_right _ _))

/-- The exact letters may be chosen afresh between consecutive paid letters. -/
inductive ReadCost (G H L : EndMat V K) : EndMat V K → ℕ → Prop where
  | direct (R) (l : L*R = R*L) (h : R*H = H*R) : ReadCost G H L R 0
  | other (R) (l : L*R = R*L) (g : R*G = G*R) : ReadCost G H L R 1
  | mul {A B a b} : ReadCost G H L A a → ReadCost G H L B b → ReadCost G H L (A*B) (a+b)
  | add {A B a b} : ReadCost G H L A a → ReadCost G H L B b → ReadCost G H L (A+B) (a+b)

theorem response_cost (F G H Z L R : EndMat V K) (total : F+G+H+Z = 1)
    (f : L*F = F*L) {a : ℕ} (word : ReadCost G H L R a) :
    (delta R (delta L H)).rank ≤ a * (4 * Z.rank) := by
  induction word with
  | direct R l h =>
    rw [← delta_order L R H l]
    simp [delta,h]
  | other R l g =>
    rw [← delta_order L R H l,one_mul]
    exact mixed_rank L R F G H Z total l f g
  | mul _ _ ia ib =>
    rw [Nat.add_mul]
    exact (delta_product_bound _ _ _).trans (Nat.add_le_add ia ib)
  | @add A B a b _ _ ia ib =>
    have e : delta (A+B) (delta L H) = delta A (delta L H) + delta B (delta L H) := by
      simp only [delta, Matrix.add_mul, Matrix.mul_add]
      abel
    rw [e,Nat.add_mul]
    exact (rank_plus _ _).trans (Nat.add_le_add ia ib)

theorem delta_approx (A R X : EndMat V K) :
    (delta A X).rank ≤ (delta R X).rank + 2*(A-R).rank := by
  have eq : delta A X = delta R X + -(delta X (A-R)) := by
    simp only [delta,Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [eq]
  exact (rank_plus _ _).trans (Nat.add_le_add le_rfl ((minus_rank _).trans (delta_rank _ _)))

/-- An approximate intertwiner cannot also commute with a test which
exchanges the two output blocks, unless the response itself is small. -/
theorem exchange_bound (R U W X J : EndMat V K) (c : W*U = U*W)
    (inv : J * delta W R = 1) :
    X.rank ≤ 2*((R-U)*X).rank + (delta W X).rank := by
  have eq : delta W R * X = W * ((R-U)*X) - ((R-U)*X)*W - (R-U)*delta W X := by
    simp only [delta,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,c]
    abel
  have lo := rank_mul_le_right J (delta W R * X)
  rw [← Matrix.mul_assoc,inv,Matrix.one_mul] at lo
  rw [eq,sub_eq_add_neg,sub_eq_add_neg] at lo
  rw [two_mul]
  exact lo.trans ((rank_plus _ _).trans (Nat.add_le_add
    ((rank_plus _ _).trans (Nat.add_le_add (rank_mul_le_right _ _)
      ((minus_rank _).trans (rank_mul_le_left _ _))))
    ((minus_rank _).trans (rank_mul_le_right _ _))))

omit [DecidableEq V] in
/-- Transporting R through H produces a correction on the left. -/
theorem transport_delta (L H R U : EndMat V K) (lr : L*R = R*L) (tr : H*R = U*H) :
    (R-U)*delta L H = delta R (delta L H) + delta L U * H := by
  simp only [delta,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
  rw [tr,lr,← Matrix.mul_assoc H R,tr,Matrix.mul_assoc]
  abel

def first (P : EndMat V K) : Op V K := P ⊗ₖ (1 : EndMat V K)
def second (P : EndMat V K) : Op V K := (1 : EndMat V K) ⊗ₖ P

theorem apart (P Q : EndMat V K) : first P * second Q = second Q * first P := by
  simp only [first,second,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]

omit [DecidableEq V] in
/-- If the intersection of two cuts vanishes, their ranks consume
disjoint dimensions in a rank factorization of the same matrix. -/
theorem zero_corner_rank (Q Y P : EndMat V K) (zero : Q*Y*P = 0) :
    (Q*Y).rank + (Y*P).rank ≤ Y.rank := by
  obtain ⟨A,B,_,_,ab,_,_⟩ := split_rank Y
  have z : (Q*A)*(B*P) = 0 := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc Q A B,ab,zero]
  have cap := rank_add_rank_le_card_of_mul_eq_zero z
  rw [Fintype.card_fin] at cap
  have h := (Nat.add_le_add (rank_mul_le_left (Q*A) B) (rank_mul_le_right A (B*P))).trans cap
  rwa [Matrix.mul_assoc Q A B,← Matrix.mul_assoc A B P,ab] at h

/-- The commutator with an idempotent exchanges its two blocks. -/
theorem delta_split_rank (Q X : EndMat V K) (qq : Q*Q = Q) :
    (Q * delta Q X).rank + ((1-Q) * delta Q X).rank ≤ (delta Q X).rank := by
  have z : Q * delta Q X * Q = 0 := by
    simp only [delta,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,qq]
    rw [Matrix.mul_assoc (Q*X) Q Q,qq,sub_self]
  have e : (1-Q) * delta Q X = delta Q X * Q := by
    simp only [delta,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,← Matrix.mul_assoc,qq]
    rw [Matrix.mul_assoc X Q Q,qq]
    abel
  rw [e]
  exact zero_corner_rank _ _ _ z

theorem match_window_cut (P U R D E : EndMat V K) (H M X Q : Op V K)
    (hm : H*M = 1) (tr : H*second R = first U*H) (res : X = delta (first P) H)
    (keep : (D ⊗ₖ E) * Q = D ⊗ₖ E)
    (agree : (D ⊗ₖ E) * (second R - first U) = 0) :
    (D * delta P U).rank * E.rank ≤ (Q * delta (second R) X).rank := by
  subst X
  have a := congrArg (fun Y => (D ⊗ₖ E)*Y*M)
    (transport_delta (first P) H (second R) (first U) (apart P R) tr)
  have e : delta (first P) (first U) = first (delta P U) := by
    simp only [first,delta,← mul_kronecker_mul,Matrix.mul_one]
    ext i j
    simp only [Matrix.sub_apply,kroneckerMap_apply,sub_mul]
  simp only [← Matrix.mul_assoc,agree,Matrix.zero_mul,Matrix.mul_add,Matrix.add_mul,e] at a
  rw [Matrix.mul_assoc _ H M,hm,Matrix.mul_one,show first (delta P U) = delta P U ⊗ₖ (1 : EndMat V K) from rfl,← mul_kronecker_mul,Matrix.mul_one] at a
  have b := eq_neg_of_add_eq_zero_right a.symm
  rw [← rank_product,b]
  refine (minus_rank _).trans ((rank_mul_le_left _ _).trans ?_)
  simpa only [← Matrix.mul_assoc,keep] using
    rank_mul_le_right (D ⊗ₖ E) (Q * delta (second R) (delta (first P) H))

theorem match_window (P U R D E : EndMat V K) (H M X : Op V K)
    (hm : H*M = 1) (tr : H*second R = first U*H) (res : X = delta (first P) H)
    (agree : (D ⊗ₖ E) * (second R - first U) = 0) :
    (D * delta P U).rank * E.rank ≤ (delta (second R) X).rank :=
  (match_window_cut P U R D E H M X 1 hm tr res (Matrix.mul_one _) agree).trans
    (rank_mul_le_right _ _)

/-- The two matching windows together use at most one response rank,
including when the transmitted projection is unbalanced. -/
theorem match_windows (P U R : EndMat V K) (H M : Op V K)
    (hm : H*M = 1) (tr : H*second R = first U*H) (uu : U*U = U) (rr : R*R = R) :
    (U * delta P U).rank * R.rank + ((1-U) * delta P U).rank * (1-R).rank ≤
      (delta (second R) (delta (first P) H)).rank := by
  have idR : second R * second R = second R := by
    rw [second,← mul_kronecker_mul,Matrix.one_mul,rr]
  refine (Nat.add_le_add ?_ ?_).trans (delta_split_rank _ _ idR)
  · apply match_window_cut P U R U R H M _ _ hm tr rfl
    · rw [second,← mul_kronecker_mul,Matrix.mul_one,rr]
    · rw [Matrix.mul_sub,second,first,← mul_kronecker_mul,← mul_kronecker_mul,
        Matrix.mul_one,Matrix.mul_one,rr,uu,sub_self]
  · apply match_window_cut P U R (1-U) (1-R) H M _ _ hm tr rfl
    · rw [Matrix.mul_sub,Matrix.mul_one,second,← mul_kronecker_mul,Matrix.mul_one,Matrix.sub_mul,
        Matrix.one_mul,rr,sub_self,kronecker_zero,sub_zero]
    · simp only [Matrix.mul_sub,second,first,← mul_kronecker_mul,Matrix.mul_one,Matrix.sub_mul,
        Matrix.one_mul,rr,uu,sub_self,kronecker_zero,zero_kronecker]

theorem match_bound (P U R : EndMat V K) (H M : Op V K)
    (hm : H*M = 1) (tr : H*second R = first U*H)
    (uu : U*U = U) (rr : R*R = R) (half : 2*R.rank = Fintype.card V) :
    (delta P U).rank * Fintype.card V ≤ 2*(delta (second R) (delta (first P) H)).rank := by
  have windows := match_windows P U R H M hm tr uu rr
  have k := rank_plus R (1-R)
  rw [add_sub_cancel,rank_one] at k
  have v := Nat.mul_le_mul_left ((1-U)*delta P U).rank (show R.rank ≤ (1-R).rank by omega)
  have p := rank_plus (U*delta P U) ((1-U)*delta P U)
  rw [← Matrix.add_mul,add_sub_cancel,Matrix.one_mul] at p
  have t := Nat.mul_le_mul_right R.rank p
  rw [Nat.add_mul] at t
  rw [← half,mul_left_comm]
  omega

theorem word_transfer (P U R W J : EndMat V K) (F G H Z M A B : Op V K)
    (total : F+G+H+Z = 1) (f : first P*F = F*first P)
    (hm : H*M = 1) (tr : H*second R = first U*H)
    (uu : U*U = U) (rr : R*R = R) (half : 2*R.rank = Fintype.card V)
    (inv : J * delta W R = 1) {a b : ℕ}
    (wa : ReadCost G H (first P) A a) (wb : ReadCost G H (first P) B b) :
    (delta (first P) H).rank ≤ 6*(a*(4*Z.rank) + 2*(second R-A).rank) +
      (b*(4*Z.rank) + 2*(second W-B).rank) := by
  let X := delta (first P) H
  have ar : (delta (second R) X).rank ≤ a*(4*Z.rank) + 2*(second R-A).rank :=
    (delta_approx _ A _).trans (Nat.add_le_add (response_cost _ _ _ _ _ _ total f wa) le_rfl)
  have aw : (delta (second W) X).rank ≤ b*(4*Z.rank) + 2*(second W-B).rank :=
    (delta_approx _ B _).trans (Nat.add_le_add (response_cost _ _ _ _ _ _ total f wb) le_rfl)
  have ji : second J * delta (second W) (second R) = 1 := by
    have e : delta (second W) (second R) = second (delta W R) := by
      simp only [second,delta,← mul_kronecker_mul,Matrix.mul_one]
      ext i j
      simp only [Matrix.sub_apply,kroneckerMap_apply,mul_sub]
    rw [e,second,second,← mul_kronecker_mul,inv,Matrix.one_mul,one_kronecker_one]
  have w := exchange_bound (second R) (first U) (second W) X (second J) (apart U W).symm ji
  have s := transport_delta (first P) H (second R) (first U) (apart P R) tr
  have dx : delta (first P) (first U) = first (delta P U) := by
    simp only [first,delta,← mul_kronecker_mul,Matrix.mul_one]
    ext i j
    simp only [Matrix.sub_apply,kroneckerMap_apply,sub_mul]
  have h := (congrArg Matrix.rank s).le.trans ((rank_plus _ _).trans
    (Nat.add_le_add le_rfl (rank_mul_le_left _ _)))
  rw [dx,show first (delta P U) = delta P U ⊗ₖ (1 : EndMat V K) from rfl,rank_product,rank_one] at h
  have m := match_bound P U R H M hm tr uu rr half
  unfold X at *
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
