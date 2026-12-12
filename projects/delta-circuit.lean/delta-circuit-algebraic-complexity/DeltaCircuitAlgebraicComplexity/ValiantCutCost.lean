import DeltaCircuitAlgebraicComplexity.ValiantCutBundle

/-! A nonnegative multiple of log rank is a concrete network cost.
At zero we use the library convention log 0 = 0. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut

variable {L R I K A B : Type} [Field K] [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype A] [Fintype B] (e : L ⊕ R ≃ I)

theorem log_nonneg (x : Tensor I A K) : 0 ≤ Real.log (value e x) := by
  by_cases hx : x = 0
  · simp [hx, zero_value]
  · exact Real.log_nonneg (by exact_mod_cast (positive e hx : 1 ≤ value e x))

theorem log_mono {x : Tensor I A K} {y : Tensor I B K} (h : Restricts x y) :
    Real.log (value e y) ≤ Real.log (value e x) := by
  by_cases hy : y = 0
  · simpa [hy, zero_value] using log_nonneg e x
  · exact Real.log_le_log (by exact_mod_cast positive e hy)
      (by exact_mod_cast monotone e h)

theorem log_product (x : Tensor I A K) (y : Tensor I B K) (h : tensor x y ≠ 0) :
    Real.log (value e (tensor x y)) = Real.log (value e x) + Real.log (value e y) := by
  have nz := (positive e h).ne'
  rw [product] at nz
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp nz
  rw [product, Nat.cast_mul, Real.log_mul (by exact_mod_cast hx) (by exact_mod_cast hy)]

theorem log_bundle {J : Type} [Fintype J] [DecidableEq J] (x : J → Tensor I A K)
    (h : bundle x ≠ 0) :
    Real.log (value e (bundle x)) = ∑ j, Real.log (value e (x j)) := by
  have nz := (positive e h).ne'
  rw [bundle_product] at nz
  rw [bundle_product, Nat.cast_prod, Real.log_prod]
  intro i hi
  exact_mod_cast (Finset.prod_ne_zero_iff.mp nz i hi)

def cost (K : Type) [Field K] (α : ℝ) (hα : 0 ≤ α) : Cost I K where
  val x := α * Real.log (value e x)
  nonneg x := mul_nonneg hα (log_nonneg e x)
  zero A := by simp [zero_value]
  unit := by simp [unit_value]
  mono h := mul_le_mul_of_nonneg_left (log_mono e h) hα
  pair_add x y h := by rw [log_product e x y h, mul_add]
  bundle_add x h := by rw [log_bundle e x h, Finset.mul_sum]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut
