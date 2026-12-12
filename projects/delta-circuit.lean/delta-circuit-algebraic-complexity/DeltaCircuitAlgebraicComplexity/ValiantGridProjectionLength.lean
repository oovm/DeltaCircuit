import DeltaCircuitAlgebraicComplexity.ValiantGridFewTerms

/-! The normalization used for broadcast width gives exactly the
Euclidean length of each projected segment, including a zero segment. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open MeasureTheory ProbabilityTheory Placement.Directions

theorem gaussian_abs_unit :
    Real.sqrt (2 * Real.pi) / 2 * (∫ x : ℝ, |x| ∂gaussianReal 0 1) = 1 := by
  have half : (∫ x : ℝ in Set.Ioi 0, x * Real.exp (-(1/2:ℝ) * x^2)) = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [integral_mul_cexp_neg_mul_sq (by norm_num : 0 < (1/2:ℂ).re)]
    norm_num
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have eq (x : ℝ) : gaussianPDFReal 0 1 x • |x| =
      (Real.sqrt (2 * Real.pi))⁻¹ * (|x| * Real.exp (-(1/2:ℝ) * |x|^2)) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, sq_abs]
    rw [show -x^2 / 2 = -(1/2:ℝ) * x^2 by ring]
    ring
  simp_rw [eq]
  rw [integral_const_mul, integral_comp_abs (f := fun x => x * Real.exp (-(1/2:ℝ) * x^2)),
    half]
  have pos : 0 < Real.sqrt (2 * Real.pi) := by positivity
  field_simp

theorem gaussian_abs_dual {d : ℕ} (L : StrongDual ℝ (Space d)) :
    Real.sqrt (2 * Real.pi) / 2 * (∫ x, |L x| ∂stdGaussian (Space d)) = ‖L‖ := by
  have law : (stdGaussian (Space d)).map L =
      (gaussianReal 0 1).map (fun t => ‖L‖ * t) := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    exact Real.coe_toNNReal _ (sq_nonneg _)
  rw [← integral_map L.continuous.aemeasurable (f := fun t : ℝ => |t|) (by fun_prop), law,
    integral_map (by fun_prop) (by fun_prop)]
  simp_rw [abs_mul, abs_of_nonneg (norm_nonneg L)]
  rw [integral_const_mul, mul_left_comm, gaussian_abs_unit, mul_one]

theorem project_segment {d : ℕ} (v : Space d) :
    Real.sqrt (2 * Real.pi) / 2 *
      (∫ x, |inner ℝ v x| ∂stdGaussian (Space d)) = ‖v‖ := by
  simpa only [InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.norm_map] using
    gaussian_abs_dual (InnerProductSpace.toDual ℝ (Space d) v)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
