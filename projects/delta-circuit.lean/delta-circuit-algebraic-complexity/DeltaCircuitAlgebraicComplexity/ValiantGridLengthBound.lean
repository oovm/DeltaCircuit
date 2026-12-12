import DeltaCircuitAlgebraicComplexity.ValiantGridRankBound

/-! The loss in geometric length is less than a third per full copy.
The coefficient of the logarithmic term is explicit for every grid. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid

open Placement Placement.Directions
variable {d N k : ℕ} {K : Type} [Field K] {c B : ℝ}

theorem reach_times_dim (d : ℕ) : reach d * d < 1/3 := by
  have small : 3 * ((d/3 : ℕ) : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (show 3*(d/3) ≤ d by omega)
  unfold reach stepSize
  rw [one_div,inv_mul_eq_div,div_mul_eq_mul_div]
  apply (div_lt_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 3)).mpr
  nlinarith [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) d)]

theorem block_terms_pos (hc : 0 < c) (h : UnderCap c (copies (fullBlock d K) N) B k) :
    0 < k := by
  have pos : 0 < (k:ℝ) * rankCap d c B :=
    lt_of_lt_of_le (by positivity) (block_rank_bound hc h)
  exact Nat.cast_pos (α := ℝ) |>.mp (pos_of_mul_pos_left pos (Real.exp_pos _).le)

theorem block_length_bound (hc : 0 < c) (h : UnderCap c (copies (fullBlock d K) N) B k) :
    (2-reach d) * (d:ℝ) * N ≤ c * Real.log B + (2-reach d) / Real.log 2 * Real.log k := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast block_terms_pos hc h
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hd : 0 < 2-reach d := by linarith [reach_lt_one d]
  have w := Real.log_le_log (by positivity) (block_rank_bound hc h)
  rw [Real.log_pow, Nat.cast_mul, rankCap, Real.log_mul hk.ne' (Real.exp_pos _).ne',
    Real.log_exp] at w
  have m := mul_le_mul_of_nonneg_left w (div_pos hd h₂).le
  convert m using 1 <;> field_simp
  ring

theorem block_gap (hc : 0 < c) (h : UnderCap c (copies (fullBlock d K) N) B k) :
    2 * (d:ℝ) * N ≤ c * Real.log B + (2 / Real.log 2) * Real.log k + N/3 := by
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast (block_terms_pos hc h : 1 ≤ k)
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have slack := mul_le_mul_of_nonneg_right (reach_times_dim d).le (Nat.cast_nonneg (α := ℝ) N)
  have coeff := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (sub_le_self (2:ℝ) (reach_nonneg d)) h₂.le) (Real.log_nonneg hk)
  linarith [block_length_bound hc h]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
