import DeltaCircuitAlgebraicComplexity.ValiantAdaptivePowers

/-! A forced prefix earns the full weighted saving before adaptive
stopping. The number of tail copies is chosen after the prefix length. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K : Type} [Field K] {c r a p b : ℝ} {u : Format (Arena d) K}

theorem Branches.forced (h : Branches c u r a) (ha : 0 < a)
    (t : Targets d K c u p) (hr : 0 ≤ r) (small : r ≤ p)
    (n m : ℕ) (lo : r^(n+m) ≤ b) (hi : a*b ≤ a^m * p^(n+1)) :
    ∃ k : ℕ, UnderCap c (copies u (n+m)) b k ∧ k * (a*b) ≤ r^m * p^(n+1) := by
  have hp := t.pos
  induction m generalizing b with
  | zero =>
    rw [pow_zero,one_mul] at hi ⊢
    exact h.adaptive ha t hr small n lo hi
  | succ m ih =>
    rw [← Nat.add_assoc, pow_succ] at lo
    rw [pow_succ',mul_assoc] at hi
    have lim := le_of_mul_le_mul_left hi ha
    obtain ⟨k,hk,le⟩ := h (copies u (n+m)) b (a*b) (r^m * p^(n+1)) (by
      intro s hs sr
      have pos := ha.trans_le hs
      have low : r^(n+m) ≤ b/s := (le_div_iff₀ pos).mpr
        ((mul_le_mul_of_nonneg_left sr (pow_nonneg hr _)).trans lo)
      have high : a*(b/s) ≤ a^m * p^(n+1) := by
        rw [← mul_div_assoc, div_le_iff₀ pos, mul_comm a]
        exact mul_le_mul lim hs ha.le (by positivity)
      obtain ⟨j,hj,w⟩ := ih low high
      exact ⟨j,hj,branch_count pos w⟩)
    rw [← Nat.add_assoc, pow_succ' r, mul_assoc]
    exact ⟨k,hk,le⟩

theorem choose_tail (hp : 0 < p) (ha : 0 < a) (hr : 0 ≤ r) (small : r < p) (m : ℕ) :
    ∃ n : ℕ, ∃ b : ℝ, 0 < b ∧ r^(n+m) ≤ b ∧ a*b ≤ a^m * p^(n+1) := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < (a^m * p) / (a * p^m) by positivity) ((div_lt_one hp).mpr small)
  rw [div_pow, div_lt_div_iff₀ (pow_pos hp _) (by positivity)] at hn
  refine ⟨n,(a^m * p^(n+1))/a,by positivity,?_,(mul_div_cancel₀ _ ha.ne').le⟩
  rw [pow_add, le_div_iff₀ ha]
  calc
    _ ≤ r^n * p^m * a := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr small.le m) (pow_nonneg hr _)) ha.le
    _ = r^n * (a * p^m) := by ring
    _ ≤ _ := hn.le.trans_eq (by rw [pow_succ]; ring)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
