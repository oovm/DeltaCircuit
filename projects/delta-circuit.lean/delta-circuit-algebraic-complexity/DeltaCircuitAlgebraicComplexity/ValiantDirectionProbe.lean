import DeltaCircuitAlgebraicComplexity.ValiantDirectionCells

/-! The observed cell can depend on the direction. A pair of probes
chosen from the same cell retains its exact mean gap after compression. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement.Directions
open MeasureTheory Mixed

variable {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
variable (D : Directions μ) {A : Type} [Fintype A] {p : X → A}

def project (d : ℕ) (z : ℕ → ℤ) (x : X) : ℝ :=
  ∑ i ∈ Finset.range d, (z i : ℝ) * D.coord i x

theorem project_integrable (d : ℕ) (z : ℕ → ℤ) :
    Integrable (D.project d z) μ :=
  integrable_finsetSum _ fun i _ => (D.integrable i).const_mul _

variable [IsProbabilityMeasure μ]

theorem cell_project (hp : ∀ a, MeasurableSet {x | p x = a})
    (d : ℕ) (z : ℕ → ℤ) (a : A) :
    (∫ x in {x | p x = a}, D.project d z x ∂μ) =
      (D.compress hp).mass a * (D.compress hp).eval d z a := by
  unfold project Frame.eval
  rw [integral_finsetSum _ (fun i _ => (D.integrable i).restrict.const_mul (z i : ℝ)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, mul_left_comm]
  exact congrArg ((z i : ℝ) * ·) (mass_centroid _ _).symm

theorem selected_mean (hp : ∀ a, MeasurableSet {x | p x = a})
    (d : ℕ) (z : ℕ → ℕ → ℤ) (u : A → ℕ) :
    (∫ x, D.project d (z (u (p x))) x ∂μ) =
      (D.compress hp).mean (fun a => (D.compress hp).eval d (z (u a)) a) := by
  rw [partition hp (fun a => D.project d (z (u a))) (fun _ => D.project_integrable _ _)]
  exact Finset.sum_congr rfl fun a _ => D.cell_project hp d _ a

theorem selected_gap (hp : ∀ a, MeasurableSet {x | p x = a})
    (d : ℕ) (z : ℕ → ℕ → ℤ) (u v : A → ℕ) :
    (∫ x, D.project d (z (u (p x))) x - D.project d (z (v (p x))) x ∂μ) =
      (D.compress hp).gap d z u v := by
  rw [partition hp (fun a x => D.project d (z (u a)) x - D.project d (z (v a)) x)
    (fun _ => (D.project_integrable _ _).sub (D.project_integrable _ _))]
  unfold Frame.gap Frame.mean
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_sub (D.project_integrable _ _).restrict (D.project_integrable _ _).restrict,
    D.cell_project hp, D.cell_project hp]

theorem selected_le_extent {s t : Profile ℕ} (d n : ℕ)
    (h : Profile.Below t s) (nd : s.slots.Nodup)
    (hp : ∀ a, MeasurableSet {x | p x = a}) (u v : A → ℕ)
    (hu : ∀ a, u a ∈ t.slots) (hv : ∀ a, v a ∈ t.slots) :
    (∫ x, D.project d (site s n (u (p x))) x -
      D.project d (site s n (v (p x))) x ∂μ) ≤ extent d (site s n) t := by
  rw [D.selected_gap hp]
  exact gap_le_extent d n h nd _ u v hu hv

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement.Directions
