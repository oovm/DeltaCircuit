import DeltaCircuitAlgebraicComplexity.ValiantAddressCharge
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Compress a law of directions along a finite observation. Each cell
keeps its mass and its mean direction. This preserves linear probes
chosen by the observation, and only decreases coordinate second moments. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement
open MeasureTheory

structure Directions {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X) where
  coord : ℕ → X → ℝ
  integrable : ∀ i, Integrable (coord i) μ
  square : ∀ i, Integrable (fun x => (coord i x)^2) μ
  moment : ∀ i, ∫ x, (coord i x)^2 ∂μ ≤ 1

namespace Directions
variable {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X} [IsProbabilityMeasure μ]
variable {A : Type} [Fintype A] {p : X → A}

omit [IsProbabilityMeasure μ] in
theorem partition (hp : ∀ a, MeasurableSet {x | p x = a})
    (f : A → X → ℝ) (hf : ∀ a, Integrable (f a) μ) :
    (∫ x, f (p x) x ∂μ) = ∑ a, ∫ x in {x | p x = a}, f a x ∂μ := by
  classical
  let g (a : A) := {x | p x = a}.indicator (f a)
  have eq : (fun x => f (p x) x) = fun x => ∑ a, g a x := by
    funext x
    simp [g, Set.indicator_apply]
  rw [eq, integral_finsetSum (f := g) _ (fun a _ => (hf a).indicator (hp a))]
  exact Finset.sum_congr rfl fun a _ => integral_indicator (hp a)

def centroid (μ : MeasureTheory.Measure X) (s : Set X) (f : X → ℝ) :=
  (∫ x in s, f x ∂μ) / μ.real s

theorem mass_centroid (s : Set X) (f : X → ℝ) :
    μ.real s * centroid μ s f = ∫ x in s, f x ∂μ := by
  by_cases h : μ.real s = 0
  · have hz := (measureReal_eq_zero_iff (measure_ne_top μ s)).mp h
    rw [h, zero_mul, MeasureTheory.Measure.restrict_eq_zero.mpr hz, integral_zero_measure]
  · unfold centroid
    exact mul_div_cancel₀ _ h

theorem centroid_square (s : Set X) (f : X → ℝ) (hf : Integrable f μ)
    (hs : Integrable (fun x => (f x)^2) μ) :
    μ.real s * (centroid μ s f)^2 ≤ ∫ x in s, (f x)^2 ∂μ := by
  let c := centroid μ s f
  have le : (∫ x in s, (2*c)*f x - c^2 ∂μ) ≤ ∫ x in s, (f x)^2 ∂μ :=
    integral_mono ((hf.restrict.const_mul _).sub (integrable_const _)) hs.restrict
      (fun x => by dsimp; nlinarith [sq_nonneg (f x - c)])
  rw [integral_sub (hf.restrict.const_mul _) (integrable_const _),
    integral_const_mul, setIntegral_const, smul_eq_mul, ← mass_centroid] at le
  unfold c at le
  linarith

variable (D : Directions μ)

def compress (hp : ∀ a, MeasurableSet {x | p x = a}) : Frame A where
  mass a := μ.real {x | p x = a}
  coord a i := centroid μ {x | p x = a} (D.coord i)
  positive _ := measureReal_nonneg
  normalized := by
    simpa using (partition (μ := μ) hp (fun _ _ => 1) (fun _ => integrable_const _)).symm
  moment i := by
    refine (Finset.sum_le_sum fun a _ =>
      centroid_square {x | p x = a} _ (D.integrable i) (D.square i)).trans ?_
    rw [← partition hp (fun _ x => (D.coord i x)^2) (fun _ => D.square i)]
    exact D.moment i

end Directions
end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement
