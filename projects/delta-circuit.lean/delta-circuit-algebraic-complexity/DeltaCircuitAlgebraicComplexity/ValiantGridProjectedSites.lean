import DeltaCircuitAlgebraicComplexity.ValiantGridMeanScan

/-! Use signed coordinate vectors for terminals and the same scaled
grid points for internal sites in every layout. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open MeasureTheory ProbabilityTheory Mixed Terminal Placement Placement.Directions
variable {d : ℕ} {K : Type} [Field K]

theorem mean_demand (K : Type) [Field K] (e : Fin d) : MeanScan (demand K e) 2 := by
  have a := mean_segment K (0 : Grid d) (.inr (e,false)) (.inr (e,true))
  have eq : ‖location (d := d) (.inr (e,false)) - location (.inr (e,true))‖ = 2 := by
    rw [EuclideanSpace.norm_eq,Finset.sum_eq_single e]
    · norm_num [location,polarity,Real.norm_eq_abs]
      exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    · intro j _ ne
      have h : e.val ≠ j.val := fun q => ne (Fin.ext q.symm)
      simp [location,h]
    · simp
  change MeanScan (demand K e) ‖location (d := d) (.inr (e,false)) -
    location (.inr (e,true))‖ at a
  rwa [eq] at a

theorem location_read (g : Grid d) (i : Fin (d+1)) (j : Fin d) :
    location (place g (.inl (.inl i))) j = stepSize d * (read g i.val j.val : ℝ) := by
  simp [location,place,read,Nat.le_of_lt_succ i.isLt,j.isLt]

theorem slot_distance (g : Grid d) (i : Fin (d+1)) (e : Fin d) (b : Bool) :
    ‖location (place g (.inl (.inl i))) - location (.inr (e,b))‖ =
      leg d (read g i.val) e.val (polarity b) (stepSize d) := by
  rw [norm_sub_rev,EuclideanSpace.norm_eq,leg,← Fin.sum_univ_eq_sum_range]
  apply congrArg Real.sqrt
  refine Finset.sum_congr rfl fun j _ => ?_
  change ‖location (d := d) (.inr (e,b)) j - location (place g (.inl (.inl i))) j‖^2 = _
  rw [location_read,Real.norm_eq_abs,sq_abs]
  rfl

theorem mean_link (K : Type) [Field K] (g : Grid d) (p : Port d) :
    MeanScan (signal K g (fun k => k = .inl (endpoint p) ∨ k = .inr p))
      (lengthAt d (read g) (stepSize d) p) := by
  have a := mean_segment K g (.inl (endpoint p)) (.inr p)
  rcases p with ⟨e,b⟩
  change MeanScan _ ‖location (place g (.inl (.inl (endpoint (e,b))))) -
    location (.inr (e,b))‖ at a
  rw [slot_distance] at a
  cases b <;> simpa only [lengthAt,endpoint,Fin.val_castSucc,Fin.val_succ,polarity,
    Bool.false_eq_true,↓reduceIte,Int.cast_neg,Int.cast_one] using a

theorem slot_height (g : Grid d) (i : Fin (d+1)) (x : Space d) :
    height x (place g (.inl (.inl i))) =
      stepSize d * (gaussian d).project d (read g i.val) x := by
  rw [height,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,gaussian_project,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply,star_trivial,location_read]
  ring

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
