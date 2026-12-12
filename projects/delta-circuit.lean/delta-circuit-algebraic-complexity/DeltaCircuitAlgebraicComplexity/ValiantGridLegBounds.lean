import DeltaCircuitAlgebraicComplexity.ValiantGridReveals

/-! The grid is nonnegative. Negative legs cannot shorten, while a
positive leg can lose at most the maximal displacement of its axis. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal Placement Placement.Directions MeasureTheory ProbabilityTheory
variable {d : ℕ}

def reach (d : ℕ) : ℝ := stepSize d * ((d/3 : ℕ) : ℝ)

theorem reach_nonneg (d : ℕ) : 0 ≤ reach d := by
  unfold reach stepSize
  positivity

theorem reach_lt_one (d : ℕ) : reach d < 1 := by
  have h : ((d/3 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.div_le_self d 3
  unfold reach stepSize
  rw [one_div,inv_mul_eq_div]
  apply (div_lt_one (by positivity : 0 < ((d:ℝ)+1)^2)).mpr
  nlinarith [sq_nonneg (d:ℝ)]

theorem read_range (g : Grid d) (i j : ℕ) :
    0 ≤ stepSize d * (read g i j : ℝ) ∧ stepSize d * (read g i j : ℝ) ≤ reach d := by
  have h : 0 ≤ stepSize d := by unfold stepSize; positivity
  unfold read
  split
  · split
    · rename_i hi hj
      have b := (g ⟨i,Nat.lt_succ_of_le hi⟩ ⟨j,hj⟩).isLt
      refine ⟨mul_nonneg h (by positivity),mul_le_mul_of_nonneg_left ?_ h⟩
      rw [Int.cast_natCast]
      exact Nat.cast_le.mpr (Nat.le_of_lt_succ b)
    · simpa using reach_nonneg d
  · simpa using reach_nonneg d

theorem leg_axis (e : Fin d) (z : ℕ → ℤ) (σ u : ℝ) :
    |σ - u * (z e.val : ℝ)| ≤ leg d z e.val σ u := by
  have h := Finset.single_le_sum (f := fun i =>
    ((if e.val = i then σ else 0) - u * (z i : ℝ))^2)
    (fun i _ => sq_nonneg _) (Finset.mem_range.mpr e.isLt)
  rw [ite_eq_left rfl] at h
  exact (Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt h)

theorem negative_leg (g : Grid d) (e : Fin d) :
    1 ≤ lengthAt d (read g) (stepSize d) (e,false) := by
  apply le_trans _ (leg_axis e (read g e.val) (-1) (stepSize d))
  exact (show (1:ℝ) ≤ -(-1 - stepSize d * (read g e.val e.val : ℝ)) by
    linarith [(read_range g e.val e.val).1]).trans (neg_le_abs _)

theorem positive_leg (g : Grid d) (e : Fin d) :
    1 - reach d ≤ lengthAt d (read g) (stepSize d) (e,true) := by
  exact (sub_le_sub_left (read_range g (e.val+1) e.val).2 1).trans
    ((le_abs_self _).trans (leg_axis e (read g (e.val+1)) 1 (stepSize d)))

theorem diagonal_nonneg (g : Grid d) (s : Profile ℕ) :
    0 ≤ stepSize d * width d (read g) s := by
  have h : 0 ≤ ∫ x, (gaussian d).spanAt d (read g) s x ∂stdGaussian (Space d) :=
    integral_nonneg (fun x => span_nonneg _ _ _ x)
  rw [span_twice] at h
  unfold width stepSize
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
