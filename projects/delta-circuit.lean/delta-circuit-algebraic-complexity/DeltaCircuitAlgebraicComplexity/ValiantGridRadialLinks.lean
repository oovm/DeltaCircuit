import DeltaCircuitAlgebraicComplexity.ValiantGridRadial

/-! The positive leg pays for one minus the clipped radius. Both
signs of every port therefore fit the same one-dimensional scan. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal Placement Placement.Directions
variable {d : ℕ}

theorem slot_axis_le (g : Grid d) (i : Fin (d+1)) (e : Fin d) :
    stepSize d * (read g i.val e.val : ℝ) ≤ ‖location (place g (.inl (.inl i)))‖ := by
  let v := location (place g (.inl (.inl i)))
  have bound : ‖v e‖^2 ≤ ∑ j, ‖v j‖^2 :=
    Finset.single_le_sum (f := fun j => ‖v j‖^2) (fun j _ => sq_nonneg _) (Finset.mem_univ e)
  have h := Real.sqrt_le_sqrt bound
  rw [Real.sqrt_sq (norm_nonneg _),← EuclideanSpace.norm_eq] at h
  rw [← location_read]
  exact (le_abs_self (v e)).trans h

theorem radial_positive (g : Grid d) (e : Fin d) :
    |radial d (place g (.inl (.inl e.succ))) - radial d (tipAt e true)| ≤
      lengthAt d (read g) (stepSize d) (e,true) := by
  let v := min (reach d) ‖location (place g (.inl (.inl e.succ)))‖
  have vr : v ≤ reach d := min_le_left _ _
  have b : stepSize d * (read g (e.val+1) e.val : ℝ) ≤ v :=
    le_min (read_range g _ _).2 (slot_axis_le g e.succ e)
  change |radialSpan d - 1 + v - radialSpan d| ≤ _
  rw [abs_of_nonpos (by linarith [reach_lt_one d])]
  apply le_trans _ (leg_axis e (read g (e.val+1)) 1 (stepSize d))
  apply le_trans _ (le_abs_self _)
  linarith

theorem radial_link (g : Grid d) (p : Port d) :
    |radial d (place g (.inl (.inl (endpoint p)))) - radial d (place g (.inl (.inr p)))| ≤
      lengthAt d (read g) (stepSize d) p := by
  rcases p with ⟨e,b⟩
  cases b
  · exact radial_negative g e
  · exact radial_positive g e

theorem radial_aligned (d : ℕ) (t : ℝ) : Aligned (fun _ => false) (radial d) t := by
  intro e h
  change radialSpan d < t at h
  change 0 < t
  linarith [(radial_bounds d).1,reach_lt_one d]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
