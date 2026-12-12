import DeltaCircuitAlgebraicComplexity.ValiantGridSinglePrice

/-! For a target power, the loss from a common rank bound need only
be charged on cuts that already see a bit in one copy. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open MeasureTheory Placement.Directions
variable {d k N : ℕ} {K : Type} [Field K]
  {y z w : Format (Arena d) K} {a b c r : ℝ}

def levelRank (h : Arena d → ℝ) (t : ℝ) (z : Format (Arena d) K) : ℕ :=
  letI := z.finite
  Cut.value (Equiv.sumCompl fun i => h i < t) z.data

def Covers (z y : Format (Arena d) K) (k : ℕ) : Prop :=
  ∀ (x : Space d) (t : ℝ), levelRank (height x) t y ≤ k * levelRank (height x) t z

theorem levelRank_copies (h : Arena d → ℝ) (t : ℝ) (z : Format (Arena d) K) (N : ℕ) :
    levelRank h t (copies z N) = levelRank h t z ^ N := by
  induction N with
  | zero =>
    rw [pow_zero]
    exact Cut.unit_value (Equiv.sumCompl fun i => h i < t) K
  | succ N ih =>
    let := z.finite
    let := (copies z N).finite
    rw [pow_succ',← ih]
    exact Cut.product (Equiv.sumCompl fun i => h i < t) z.data (copies z N).data

theorem MeanScan.compare (hy : MeanScan y a) (hz : MeanScan z b) (hw : MeanScan w c)
    (le : ∀ (x : Space d) (t : ℝ), sweep (height x) y t ≤
      sweep (height x) z t + r * sweep (height x) w t) :
    a ≤ b + r * c := by
  obtain ⟨f,hf,fi,rfl⟩ := hy
  obtain ⟨g,hg,gi,rfl⟩ := hz
  obtain ⟨j,hj,ji,rfl⟩ := hw
  have h (x : Space d) : f x ≤ g x + r * j x := by
    rw [← (hf x).total,← (hg x).total,← (hj x).total,← integral_const_mul,
      ← integral_add (hg x).integrable ((hj x).integrable.const_mul r)]
    exact integral_mono (hf x).integrable
      ((hg x).integrable.add ((hj x).integrable.const_mul r)) (le x)
  rw [mul_left_comm r,← mul_add,← integral_const_mul r j,← integral_add gi (ji.const_mul r)]
  exact mul_le_mul_of_nonneg_left (integral_mono fi (gi.add (ji.const_mul r)) h) (by positivity)

theorem MeanScan.copies (h : MeanScan y a) (n : ℕ) :
    MeanScan (Grid.copies y n) (n*a) := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul]; exact mean_unit _ _
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,add_comm _ a]; exact h.pair ih

theorem rank_log_slack {u v : ℕ} (hk : 0 < k) (hu : 0 < u) (hv : 0 < v)
    (h : u^N ≤ k * v) :
    Real.log ((u^N : ℕ) : ℝ) / Real.log 2 ≤ Real.log v / Real.log 2 +
      (Real.log k / Real.log 2) * (Real.log u / Real.log 2) := by
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have vp : (1:ℝ) ≤ v := by exact_mod_cast hv
  rcases eq_or_lt_of_le (show 1 ≤ u from hu) with e | e
  · rw [← e,one_pow,Nat.cast_one,Real.log_one,zero_div,mul_zero,add_zero]
    exact div_nonneg (Real.log_nonneg vp) lp.le
  have le := Real.log_le_log (by exact_mod_cast (pow_pos hu N) :
    (0:ℝ) < ((u^N : ℕ) : ℝ)) (Nat.cast_le.mpr h)
  rw [Nat.cast_mul,Real.log_mul (by linarith) (by linarith),add_comm] at le
  have unit : 1 ≤ Real.log u / Real.log 2 :=
    (one_le_div lp).mpr (Real.log_le_log (by norm_num) (by exact_mod_cast e : (2:ℝ) ≤ u))
  apply le_trans (div_le_div_of_nonneg_right le lp.le)
  rw [add_div]
  exact add_le_add le_rfl (le_mul_of_one_le_right (div_nonneg (Real.log_nonneg kp) lp.le) unit)

theorem MeanScan.cover_bound (hy : MeanScan y a) (hz : MeanScan z b)
    (hk : 0 < k) (h : Covers z (Grid.copies y N) k) :
    N * a ≤ b + (Real.log k / Real.log 2) * a := by
  apply (hy.copies N).compare hz hy
  intro x t
  let := y.finite
  let := z.finite
  let e := Equiv.sumCompl fun i => height x i < t
  obtain ⟨_,fy,_⟩ := hy
  obtain ⟨_,fz,_⟩ := hz
  have le := h x t
  rw [levelRank_copies] at le
  change Real.log (levelRank (height x) t (Grid.copies y N)) / Real.log 2 ≤ _
  rw [levelRank_copies]
  exact rank_log_slack hk (Cut.positive e (fy x).nz) (Cut.positive e (fz x).nz) le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
