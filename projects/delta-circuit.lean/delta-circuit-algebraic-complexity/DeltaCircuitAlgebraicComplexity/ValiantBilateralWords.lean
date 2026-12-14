import DeltaCircuitAlgebraicComplexity.ValiantResponseWords

/-! Reading both legs of the same residual. Products of arbitrary length
are charged by occurrences of letters outside the stabilizer of H. -/
noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Kronecker
variable {K V : Type} [Field K] [Fintype V] [DecidableEq V]

inductive LegCost (leg : EndMat V K → Op V K) (F H : Op V K) :
    EndMat V K → ℕ → Prop where
  | free (P) (h : leg P*H = H*leg P) : LegCost leg F H P 0
  | paid (P) (h : leg P*F = F*leg P) : LegCost leg F H P 1
  | mul {P Q a b} : LegCost leg F H P a → LegCost leg F H Q b → LegCost leg F H (P*Q) (a+b)
  | add {P Q a b} : LegCost leg F H P a → LegCost leg F H Q b → LegCost leg F H (P+Q) (a+b)

omit [DecidableEq V] in
theorem leg_bound (leg : EndMat V K → Op V K) (F H X : Op V K) (k : ℕ)
    (mul : ∀ A B, leg (A*B) = leg A * leg B)
    (add : ∀ A B, leg (A+B) = leg A + leg B)
    (free : ∀ A, leg A*H = H*leg A → (delta (leg A) X).rank ≤ 0)
    (paid : ∀ A, leg A*F = F*leg A → (delta (leg A) X).rank ≤ k)
    {P : EndMat V K} {a : ℕ} (p : LegCost leg F H P a) :
    (delta (leg P) X).rank ≤ a*k := by
  induction p with
  | free A h => simpa using free A h
  | paid A h => simpa using paid A h
  | mul _ _ i j =>
    rw [mul,Nat.add_mul]
    exact (delta_product_bound _ _ _).trans (Nat.add_le_add i j)
  | @add A B a b _ _ i j =>
    have eq : delta (leg A + leg B) X = delta (leg A) X + delta (leg B) X := by
      simp only [delta,Matrix.add_mul,Matrix.mul_add]
      abel
    rw [add,eq,Nat.add_mul]
    exact (rank_plus _ _).trans (Nat.add_le_add i j)

theorem second_cost (F G H Z : Op V K) (total : F+G+H+Z = 1)
    {P Q : EndMat V K} {b : ℕ} (p : first P*F = F*first P)
    (r : LegCost second G H Q b) :
    (delta (second Q) (delta (first P) H)).rank ≤ b*(4*Z.rank) := by
  refine leg_bound second G H _ _ ?_ ?_ ?_ ?_ r
  · intro A B
    simp only [second,← mul_kronecker_mul,Matrix.one_mul]
  · intro A B
    ext i j
    simp only [second,kroneckerMap_apply,Matrix.add_apply,mul_add]
  · intro A h
    rw [← delta_order _ _ _ (apart P A)]
    simp [delta,h]
  · intro A h
    rw [← delta_order _ _ _ (apart P A)]
    exact mixed_rank _ _ _ _ _ _ total (apart P A) p h

theorem bilateral (F G H Z : Op V K) (total : F+G+H+Z = 1)
    {P Q : EndMat V K} {a b : ℕ} (p : LegCost first F H P a)
    (r : LegCost second G H Q b) :
    (delta (first P) (delta (second Q) H)).rank ≤ a*(b*(4*Z.rank)) := by
  refine leg_bound first F H _ _ ?_ ?_ ?_ ?_ p
  · intro A B
    simp only [first,← mul_kronecker_mul,Matrix.one_mul]
  · intro A B
    ext i j
    simp only [first,kroneckerMap_apply,Matrix.add_apply,add_mul]
  · intro A h
    rw [delta_order _ _ _ (apart A Q)]
    simp [delta,h]
  · intro A h
    rw [delta_order _ _ _ (apart A Q)]
    exact second_cost _ _ _ _ total h r

theorem leg_error (P A R B : EndMat V K) (H : Op V K) :
    (delta (first P) (delta (second R) H)).rank ≤
      (delta (first A) (delta (second B) H)).rank +
        2*(Fintype.card V*((P-A).rank+(R-B).rank)) := by
  have e : first P - first A = first (P-A) := by
    ext i j
    simp only [first,kroneckerMap_apply,Matrix.sub_apply,sub_mul]
  have f : second R - second B = second (R-B) := by
    ext i j
    simp only [second,kroneckerMap_apply,Matrix.sub_apply,mul_sub]
  have x := delta_approx (first P) (first A) (delta (second R) H)
  have y := delta_approx (second R) (second B) (delta (first A) H)
  rw [e,show first (P-A) = (P-A) ⊗ₖ (1 : EndMat V K) from rfl,rank_product,rank_one,
    Nat.mul_comm (P-A).rank] at x
  rw [f,show second (R-B) = (1 : EndMat V K) ⊗ₖ (R-B) from rfl,rank_product,rank_one,
    ← delta_order _ _ _ (apart A R),← delta_order _ _ _ (apart A B)] at y
  rw [Nat.mul_add (Fintype.card V)]
  omega

/-- The left read need not be a projection. Only the transmitted right
projection must have half rank. Errors are measured on the original legs. -/
theorem bilateral_floor (F G H Z M : Op V K) (total : F+G+H+Z = 1) (hm : H*M = 1)
    (P U R : EndMat V K) (tr : H*second R = first U*H)
    (uu : U*U = U) (rr : R*R = R) (half : 2*R.rank = Fintype.card V)
    {A B : EndMat V K} {a b : ℕ} (p : LegCost first F H A a)
    (r : LegCost second G H B b) :
    (delta P U).rank * Fintype.card V ≤ 16*a*b*Z.rank +
      8*Fintype.card V*((P-A).rank+(R-B).rank) := by
  have u := match_bound P U R H M hm tr uu rr half
  rw [← delta_order _ _ _ (apart P R)] at u
  refine u.trans ((Nat.mul_le_mul_left _ ((leg_error P A R B H).trans
    (Nat.add_le_add (bilateral _ _ _ _ total p r) le_rfl))).trans_eq ?_)
  ring

theorem bilateral_exact (F G H Z M : Op V K) (total : F+G+H+Z = 1) (hm : H*M = 1)
    (P U R : EndMat V K) (tr : H*second R = first U*H)
    (uu : U*U = U) (rr : R*R = R) (half : 2*R.rank = Fintype.card V)
    {a b : ℕ} (p : LegCost first F H P a) (r : LegCost second G H R b)
    (full : (delta P U).rank = Fintype.card V) :
    Fintype.card V^2 ≤ 16*a*b*Z.rank := by
  have z := bilateral_floor _ _ _ _ _ total hm P U R tr uu rr half p r
  simpa only [full,sub_self,rank_zero,zero_add,mul_zero,add_zero,sq] using z

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
