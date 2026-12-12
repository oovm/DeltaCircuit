import DeltaCircuitAlgebraicComplexity.ValiantTensorGauge

/-! Convert multiplicative gauges to site costs. Ordinary subadditivity
before taking logs pays a single bit, uniformly in the alphabet. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Terminal
variable {I K A B : Type} [Field K] [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype A] [Fintype B]

namespace Gauge
variable (F : Gauge I K)

theorem positive {x : Tensor I A K} (hx : x ≠ 0) : 0 < F.val (box x) :=
  zero_lt_one.trans_le (F.one_le hx)

theorem log_nonneg (x : Tensor I A K) : 0 ≤ Real.log (F.val (box x)) := by
  by_cases h : x = 0
  · rw [h, F.zero, Real.log_zero]
  exact Real.log_nonneg (F.one_le h)

theorem log_mono {x : Tensor I A K} {y : Tensor I B K} (h : Restricts x y) :
    Real.log (F.val (box y)) ≤ Real.log (F.val (box x)) := by
  by_cases hy : y = 0
  · rw [hy, F.zero, Real.log_zero]
    exact F.log_nonneg x
  exact Real.log_le_log (F.positive hy) (F.mono h)

def cost (c : ℝ) (hc : 0 ≤ c) : Cost I K where
  val x := c * Real.log (F.val (box x))
  nonneg x := mul_nonneg hc (F.log_nonneg x)
  zero A := by intro; rw [F.zero, Real.log_zero, mul_zero]
  unit := by
    change c * Real.log (F.val (oneBox I K)) = 0
    rw [F.unit, Real.log_one, mul_zero]
  mono h := mul_le_mul_of_nonneg_left (F.log_mono h) hc
  pair_add x y h := by
    have nz := (F.positive h).ne'
    rw [F.product] at nz
    obtain ⟨a,b⟩ := mul_ne_zero_iff.mp nz
    rw [F.product, Real.log_mul a b, mul_add]
  bundle_add x h := by
    have nz := (F.positive h).ne'
    rw [F.bundle_product] at nz
    rw [F.bundle_product, Real.log_prod, Finset.mul_sum]
    exact fun i hi => Finset.prod_ne_zero_iff.mp nz i hi

theorem addition {c b : ℝ} (hc : 0 ≤ c) (hb : c * Real.log 2 ≤ b) :
    BinaryBound (fun x : Tensor I A K => (F.cost c hc).val x) b := by
  intro x y hx hy hn
  have factor (z : Tensor I A K) (hz : z ≠ 0)
      (h : F.val (box (x+y)) ≤ 2 * F.val (box z)) :
      (F.cost c hc).val (x+y) ≤ (F.cost c hc).val z + b := by
    have le := Real.log_le_log (F.positive hn) h
    rw [Real.log_mul (by norm_num) (F.positive hz).ne', add_comm (Real.log 2)] at le
    have scaled := mul_le_mul_of_nonneg_left le hc
    rw [mul_add] at scaled
    exact scaled.trans (add_le_add_right hb _)
  rcases le_total (F.val (box x)) (F.val (box y)) with h | h
  · exact (factor y hy (by linarith [F.add x y])).trans (add_le_add_left (le_max_right _ _) _)
  · exact (factor x hx (by linarith [F.add x y])).trans (add_le_add_left (le_max_left _ _) _)

end Gauge

namespace Grid
theorem separation_of_gauge (h : ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧
    ∃ (F : Gauge (Arena d) K) (c : ℝ) (hc : 0 ≤ c), Tests (F.cost c hc)) :
    VF K ⊂ VBP K := by
  apply separation_of_arena
  intro N
  obtain ⟨d,hd,F,c,hc,t⟩ := h N
  obtain ⟨B,hB⟩ := exists_nat_gt (c * Real.log 2)
  exact ⟨d,B,hd,F.cost c hc,t,addition_of_global _ fun w => F.addition hc hB.le⟩

end Grid
end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
