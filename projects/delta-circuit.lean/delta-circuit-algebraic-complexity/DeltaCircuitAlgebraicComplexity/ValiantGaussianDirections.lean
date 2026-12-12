import DeltaCircuitAlgebraicComplexity.ValiantProjectionSpan
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Use genuine standard Gaussians on the first d axes and zero elsewhere.
Reflection turns the two extrema into two copies of one support integral. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement.Directions
open MeasureTheory ProbabilityTheory Mixed

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def axisMap (d i : ℕ) : StrongDual ℝ (Space d) :=
  if h : i < d then EuclideanSpace.proj ⟨i,h⟩ else 0

theorem axis_norm (d i : ℕ) : ‖axisMap d i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul, axisMap]
  split
  · next hi => exact PiLp.norm_apply_le x ⟨i,hi⟩
  · simp

theorem axis_second (d i : ℕ) :
    (∫ x, (axisMap d i x)^2 ∂stdGaussian (Space d)) ≤ 1 := by
  have eq := variance_dual_stdGaussian (axisMap d i)
  rw [variance_eq_integral (axisMap d i).continuous.aemeasurable,
    integral_strongDual_stdGaussian] at eq
  simp only [sub_zero] at eq
  rw [eq]
  exact pow_le_one₀ (norm_nonneg _) (axis_norm d i)

def gaussian (d : ℕ) : Directions (stdGaussian (Space d)) where
  coord i := axisMap d i
  integrable i := (IsGaussian.memLp_two_id.continuousLinearMap_comp
    (axisMap d i)).integrable (by norm_num)
  square i := (IsGaussian.memLp_two_id.continuousLinearMap_comp (axisMap d i)).integrable_sq
  moment := axis_second d

theorem gaussian_project (d : ℕ) (z : ℕ → ℤ) (x : Space d) :
    (gaussian d).project d z x = ∑ i : Fin d, (z i.val : ℝ) * x i := by
  unfold project
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [gaussian, axisMap, i.isLt]

def peak (d : ℕ) (z : ℕ → ℕ → ℤ) (t : Profile ℕ) (x : Space d) :=
  t.slots.toFinset.sup' (slot_nonempty t) (fun i => (gaussian d).project d (z i) x)

theorem peak_reflect (d : ℕ) (z : ℕ → ℕ → ℤ) (t : Profile ℕ) (x : Space d) :
    peak d z t (-x) = t.slots.toFinset.sup' (slot_nonempty t)
      (fun i => -(gaussian d).project d (z i) x) := by
  apply Finset.sup'_congr _ rfl
  intro i _
  simp [project, gaussian, Finset.sum_neg_distrib]

theorem span_twice (d : ℕ) (z : ℕ → ℕ → ℤ) (t : Profile ℕ) :
    (∫ x, (gaussian d).spanAt d z t x ∂stdGaussian (Space d)) =
      2 * ∫ x, peak d z t x ∂stdGaussian (Space d) := by
  let μ := stdGaussian (Space d)
  let R : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.neg ℝ
  have hp : Integrable (peak d z t) μ :=
    peak_integrable _ _ (fun i => (gaussian d).project d (z i))
      (fun _ => (gaussian d).project_integrable _ _)
  have hm : μ.map R = μ := stdGaussian_map R
  have hr : (∫ x, peak d z t (-x) ∂μ) = ∫ x, peak d z t x ∂μ := by
    have h := integral_map (μ := μ) (f := peak d z t) R.continuous.aemeasurable
      (by rw [hm]; exact hp.aestronglyMeasurable)
    rw [hm] at h
    exact h.symm
  simp_rw [peak_reflect] at hr
  change (∫ x, peak d z t x + t.slots.toFinset.sup' (slot_nonempty t)
      (fun i => -(gaussian d).project d (z i) x) ∂μ) = 2 * ∫ x, peak d z t x ∂μ
  rw [integral_add hp (peak_integrable _ (slot_nonempty t)
    (fun i x => -(gaussian d).project d (z i) x)
    (fun _ => ((gaussian d).project_integrable _ _).neg)), hr, two_mul]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement.Directions
