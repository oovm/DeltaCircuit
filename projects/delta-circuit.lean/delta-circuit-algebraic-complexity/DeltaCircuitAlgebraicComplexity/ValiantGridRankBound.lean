import DeltaCircuitAlgebraicComplexity.ValiantGridStockToll

/-! Pin the output once for the whole sum. A different stock and a
different local decoder are allowed for every summand. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid

variable {d : ℕ} {K A : Type} [Field K] [Fintype A]
  {c p B : ℝ} {f : Tensor (Arena d) A K} {k : ℕ}

def rankCap (d : ℕ) (c B : ℝ) : ℝ :=
  Real.exp (Real.log 2 * (c * Real.log B) / (2-reach d))

theorem Single.observed_le (h : Single c (box f) p) (hc : 0 < c) (le : p ≤ B) (a : A) :
    (Cut.value (ports d) (observe a f) : ℝ) ≤ rankCap d c B := by
  have hlog := Real.log_le_log h.pos le
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hc.le)
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have bound := (h.observed_log hc a).trans hmul
  have pos : 0 < 2-reach d := by linarith [reach_lt_one d]
  rcases Nat.eq_zero_or_pos (Cut.value (ports d) (observe a f)) with z | hz
  · rw [z,Nat.cast_zero]
    exact (Real.exp_pos _).le
  unfold rankCap
  apply (Real.log_le_iff_le_exp (by exact_mod_cast hz :
    (0:ℝ) < Cut.value (ports d) (observe a f))).mp
  apply (le_div_iff₀ pos).mpr
  rw [mul_comm]
  exact bound

theorem Capped.observed_le (h : Capped d K c A B f k) (hc : 0 < c) (a : A) :
    (Cut.value (ports d) (observe a f) : ℝ) ≤ k * rankCap d c B := by
  induction h with
  | zero =>
    change (Cut.value (ports d) (0 : Terminal.Table d A K) : ℝ) ≤ _
    rw [Cut.zero_value,Nat.cast_zero,zero_mul]
  | term t le =>
    rw [Nat.cast_one,one_mul]
    exact t.observed_le hc le a
  | @plus x y _ _ _ _ i j =>
    rw [Nat.cast_add,add_mul]
    have w := Nat.cast_le (α := ℝ) |>.mpr (observe_add a x y)
    rw [Nat.cast_add] at w
    exact w.trans (add_le_add i j)

theorem block_rank_bound {N : ℕ} (hc : 0 < c)
    (h : UnderCap c (copies (fullBlock d K) N) B k) :
    (2:ℝ)^(d*N) ≤ k * rankCap d c B := by
  let u := copies (fullBlock d K) N
  let := u.finite
  obtain ⟨a,ha⟩ := reveals_copies d K N
  have le := Capped.observed_le (A := u.alphabet) (f := u.data) h hc a
  rw [ha,Nat.cast_pow,Nat.cast_ofNat] at le
  exact le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
