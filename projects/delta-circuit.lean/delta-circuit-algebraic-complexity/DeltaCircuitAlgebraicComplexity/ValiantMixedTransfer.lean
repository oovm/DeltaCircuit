import DeltaCircuitAlgebraicComplexity.ValiantCrossRead

/-! Two commuting tests on a common implementation. The corner estimate
keeps the two preservation errors and the transfer error separate. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Kronecker

variable {K V Q : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]

def delta (P M : EndMat V K) := P*M - M*P

omit [DecidableEq V] in
theorem delta_add (P M N : EndMat V K) :
    delta P (M+N) = delta P M + delta P N := by
  simp only [delta, Matrix.mul_add, Matrix.add_mul]
  abel

omit [DecidableEq V] in
theorem delta_order (P Q M : EndMat V K) (comm : P*Q = Q*P) :
    delta P (delta Q M) = delta Q (delta P M) := by
  simp only [delta, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc]
  rw [comm, Matrix.mul_assoc M Q P, ← comm, ← Matrix.mul_assoc]
  abel

theorem minus_rank (M : EndMat V K) : (-M).rank ≤ M.rank := by
  simpa using rank_mul_le_right (-(1 : EndMat V K)) M

theorem delta_rank (P M : EndMat V K) : (delta P M).rank ≤ 2*M.rank := by
  rw [delta, sub_eq_add_neg, two_mul]
  exact (rank_plus _ _).trans (Nat.add_le_add (rank_mul_le_right _ _)
    ((minus_rank _).trans (rank_mul_le_left _ _)))

theorem mixed_rank (P Q F G H Z : EndMat V K)
    (total : F+G+H+Z = 1) (comm : P*Q = Q*P) (f : P*F = F*P) (g : Q*G = G*Q) :
    (delta P (delta Q H)).rank ≤ 4*Z.rank := by
  have eq := congrArg (fun X => delta P (delta Q X)) total
  have a : delta P (delta Q F) = 0 := by
    rw [delta_order _ _ _ comm]
    simp [delta,f]
  have b : delta P (delta Q G) = 0 := by simp [delta,g]
  simp only [delta_add,a,b,zero_add,show delta P (delta Q 1) = 0 by simp [delta]] at eq
  rw [eq_neg_of_add_eq_zero_left eq]
  have z := (minus_rank _).trans (delta_rank P (delta Q Z))
  have h := delta_rank Q Z
  omega

/-- Compression from the Q input outside P to the P output outside Q. -/
theorem corner_rank (P Q F G H Z : EndMat V K)
    (total : F+G+H+Z = 1) (comm : P*Q = Q*P) (pp : P*P = P) :
    (P*(1-Q)*H*((1-P)*Q)).rank ≤
      (P*F*(1-P)).rank + ((1-Q)*G*Q).rank + Z.rank := by
  let L := P*(1-Q)
  let R := (1-P)*Q
  have a : L = (1-Q)*P := by simp [L,Matrix.mul_sub,Matrix.sub_mul,comm]
  have b : R = Q*(1-P) := by simp [R,Matrix.mul_sub,Matrix.sub_mul,comm]
  have e : L*R = 0 := by
    rw [a,show R = (1-P)*Q from rfl,← Matrix.mul_assoc,Matrix.mul_assoc _ P,
      Matrix.mul_sub,Matrix.mul_one,pp,sub_self,Matrix.mul_zero,Matrix.zero_mul]
  have cut (X Y M : EndMat V K) : (X*M*Y).rank ≤ M.rank :=
    (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  have f : (L*F*R).rank ≤ (P*F*(1-P)).rank := by
    rw [a,show R = (1-P)*Q from rfl,← Matrix.mul_assoc,Matrix.mul_assoc _ P F,
      Matrix.mul_assoc _ (P*F)]
    exact cut _ _ _
  have g : (L*G*R).rank ≤ ((1-Q)*G*Q).rank := by
    rw [b,show L = P*(1-Q) from rfl,← Matrix.mul_assoc,Matrix.mul_assoc P _ G,
      Matrix.mul_assoc P _ Q]
    exact cut _ _ _
  have h := congrArg (fun M => L*M*R) total
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,e] at h
  have t : L*H*R = -(L*F*R + L*G*R + L*Z*R) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← h]
    abel
  change (L*H*R).rank ≤ _
  rw [t]
  exact (minus_rank _).trans ((rank_plus _ _).trans (Nat.add_le_add
    ((rank_plus _ _).trans (Nat.add_le_add f g)) (cut _ _ _)))

/-- The missing rank is charged to one residual, not separately per input.
Only a one-way inclusion H(im Q) ⊆ im P is needed in the exact case. -/
theorem transfer_rank (P Q F G H Z : EndMat V K)
    (total : F+G+H+Z = 1) (comm : P*Q = Q*P) (pp : P*P = P) :
    ((1-P)*Q).rank ≤ (P*Q).rank + (Fintype.card V - H.rank) +
      ((1-P)*H*Q).rank + ((P*F*(1-P)).rank + ((1-Q)*G*Q).rank + Z.rank) := by
  let R := (1-P)*Q
  have flip : R = Q*(1-P) := by simp [R, Matrix.mul_sub, Matrix.sub_mul,comm]
  have h : R.rank ≤ (H*R).rank + (Fintype.card V - H.rank) := by
    obtain ⟨U,W,L,D,eq,hu,hw⟩ := split_rank H
    have id : H*(D*L)*H = H := by
      have h : U*W*(D*L)*(U*W) = U*W := by
        rw [← Matrix.mul_assoc (U*W) D L,Matrix.mul_assoc U W D,hw,Matrix.mul_one,
          Matrix.mul_assoc U L,← Matrix.mul_assoc L U W,hu,Matrix.one_mul]
      simpa only [eq] using h
    let B := (D*L)*H
    have e : R = (D*L)*(H*R) + (1-B)*R := by
      rw [← Matrix.mul_assoc,← Matrix.add_mul,show D*L*H = B from rfl,add_sub_cancel,Matrix.one_mul]
    have bd : (1-B).rank ≤ Fintype.card V - H.rank := by
      have z : H*(1-B) = 0 := by
        rw [Matrix.mul_sub,Matrix.mul_one,show B = (D*L)*H from rfl,← Matrix.mul_assoc,id,sub_self]
      have sub : LinearMap.range (1-B).mulVecLin ≤ LinearMap.ker H.mulVecLin := by
        rintro _ ⟨v,rfl⟩
        rw [LinearMap.mem_ker,← LinearMap.comp_apply,← mulVecLin_mul,z,mulVecLin_zero]
        rfl
      have b := Submodule.finrank_mono sub
      have t := H.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_pi] at t
      change Module.finrank K (LinearMap.range (1-B).mulVecLin) ≤
        Fintype.card V - Module.finrank K (LinearMap.range H.mulVecLin)
      omega
    exact (congrArg Matrix.rank e).le.trans ((rank_plus _ _).trans
      (Nat.add_le_add (rank_mul_le_right _ _) ((rank_mul_le_left _ _).trans bd)))
  have split : H*R = (P*Q)*(H*R) + (P*(1-Q)*H*R) + ((1-P)*H*Q)*(1-P) := by
    rw [Matrix.mul_assoc (P*(1-Q)),← Matrix.add_mul,← Matrix.mul_add,add_sub_cancel,
      Matrix.mul_one, Matrix.mul_assoc ((1-P)*H),← flip, Matrix.mul_assoc (1-P),
      ← Matrix.add_mul,add_sub_cancel,Matrix.one_mul]
  have b := (congrArg Matrix.rank split).le.trans ((rank_plus _ _).trans (Nat.add_le_add
    ((rank_plus _ _).trans (Nat.add_le_add (rank_mul_le_left _ _) (corner_rank P Q F G H Z total comm pp)))
    (rank_mul_le_left _ _)))
  change R.rank ≤ _
  omega

/-- A transfer of a quarter of the directions forces an eighth of the
ambient rank in the error budget, independently of the size of the field. -/
theorem quarter_transfer (P Q : EndMat V K) (F G H Z : Op V K)
    (total : F+G+H+Z = 1) (pp : P*P = P)
    (a : 4*P.rank = Fintype.card V) (b : 4*Q.rank = Fintype.card V) :
    let L := P ⊗ₖ (1 : EndMat V K)
    let R := (1 : EndMat V K) ⊗ₖ Q
    Fintype.card V ^ 2 ≤ 8*((Fintype.card (V × V) - H.rank) +
      ((1-L)*H*R).rank + ((L*F*(1-L)).rank + ((1-R)*G*R).rank + Z.rank)) := by
  intro L R
  have c : L*R = R*L := by
    simp only [L,R,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have e : L*L = L := by simp only [L,← mul_kronecker_mul,pp,Matrix.one_mul]
  have h := transfer_rank L R F G H Z total c e
  have w : R.rank ≤ ((1-L)*R).rank + (L*R).rank := by
    have x := rank_plus ((1-L)*R) (L*R)
    rw [← Matrix.add_mul,sub_add_cancel,Matrix.one_mul] at x
    exact x
  have k : 16*(L*R).rank = Fintype.card V ^ 2 := by
    unfold L R
    rw [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,rank_product,
      show 16*(P.rank*Q.rank) = 4*P.rank*(4*Q.rank) by ring,a,b,sq]
  have j : 4*R.rank = Fintype.card V ^ 2 := by
    unfold R
    rw [rank_product,rank_one,mul_left_comm,b,sq]
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
