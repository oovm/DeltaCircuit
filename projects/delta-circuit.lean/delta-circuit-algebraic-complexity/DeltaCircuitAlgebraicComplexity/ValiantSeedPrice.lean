import DeltaCircuitAlgebraicComplexity.ValiantSeedExtraction

/-! Geometric prices are equivalent to homogeneous bounds on the
relative growth of a multiplicative gauge in every tensor context. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Projective
variable {I K A : Type} [Field K] [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A]
  {S : Seed I K} {F : Gauge I K} {c b : ℝ}

omit [Nonempty I] in
theorem Seed.transfer_upper (hf : F.val ∈ S.states) (x : Format I K)
    (h : ∀ z, S.raw z x ≤ b * S.val z) : F.val x ≤ b := by
  have le : F.val x ≤ b * F.val (oneBox I K) := Seed.holds hf (ev x) (b • ev _) fun z => by
    change S.raw z x ≤ b * S.raw z (oneBox I K)
    rw [S.raw_unit]
    exact h z
  rwa [F.unit, mul_one] at le

omit [Nonempty I] in
theorem Seed.transfer_lower (hf : F.val ∈ S.states) (x : Format I K)
    (h : ∀ z, b * S.val z ≤ S.raw z x) : b ≤ F.val x := by
  have le : b * F.val (oneBox I K) ≤ F.val x := Seed.holds hf (b • ev _) (ev x) fun z => by
    change b * S.raw z (oneBox I K) ≤ S.raw z x
    rw [S.raw_unit]
    exact h z
  rwa [F.unit, mul_one] at le

theorem Gauge.cost_le_iff (F : Gauge I K) (hc : 0 < c) {x : Tensor I A K}
    (hx : x ≠ 0) :
    (F.cost c hc.le).val x ≤ b ↔ F.val (box x) ≤ Real.exp (b / c) := by
  change c * Real.log (F.val (box x)) ≤ b ↔ _
  rw [mul_comm, ← le_div_iff₀ hc, Real.log_le_iff_le_exp (F.positive hx)]

theorem Gauge.le_cost_iff (F : Gauge I K) (hc : 0 < c) {x : Tensor I A K}
    (hx : x ≠ 0) :
    b ≤ (F.cost c hc.le).val x ↔ Real.exp (b / c) ≤ F.val (box x) := by
  change b ≤ c * Real.log (F.val (box x)) ↔ _
  rw [mul_comm, ← div_le_iff₀ hc, Real.le_log_iff_exp_le (F.positive hx)]

def Gauge.seed (F : Gauge I K) : Seed I K := { F with }

theorem Gauge.context_upper (F : Gauge I K) (x : Format I K) (h : F.val x ≤ b)
    (z : Format I K) : F.seed.raw z x ≤ b * F.seed.val z := by
  change F.val (z.pair x) ≤ b * F.val z
  rw [F.mul, mul_comm]
  exact mul_le_mul_of_nonneg_right h (F.seed.nonneg z)

theorem Gauge.context_lower (F : Gauge I K) (x : Format I K) (h : b ≤ F.val x)
    (z : Format I K) : b * F.seed.val z ≤ F.seed.raw z x := by
  change b * F.val z ≤ F.val (z.pair x)
  rw [F.mul, mul_comm b]
  exact mul_le_mul_of_nonneg_left h (F.seed.nonneg z)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
