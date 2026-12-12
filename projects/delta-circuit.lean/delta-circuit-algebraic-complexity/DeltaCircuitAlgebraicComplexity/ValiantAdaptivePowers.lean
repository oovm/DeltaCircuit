import DeltaCircuitAlgebraicComplexity.ValiantAdaptiveBranches

/-! Expand expensive branches and stop as soon as the remaining copies
fit under the cap. The overshoot factor depends on one expansion only. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K : Type} [Field K] {c r a p b : ℝ} {u : Format (Arena d) K}

def copies (u : Format (Arena d) K) : ℕ → Format (Arena d) K
  | 0 => oneBox _ _
  | n+1 => u.pair (copies u n)

theorem Targets.copies (t : Targets d K c u p) (n : ℕ) :
    Targets d K c (Grid.copies u n) (p^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .empty
  | succ n ih => rw [pow_succ']; exact .pair t ih

theorem Targets.stop (t : Targets d K c u p) (h : p ≤ b) : UnderCap c u b 1 := by
  let := u.finite
  exact Capped.term (A := u.alphabet) (u := u.data) t.single_term h

theorem branch_count {k : ℕ} {t l : ℝ} (ht : 0 < t)
    (h : k * (a * (b / t)) ≤ l) : k * (a*b) ≤ t*l := by
  rw [← mul_div_assoc, ← mul_div_assoc] at h
  exact ((div_le_iff₀ ht).mp h).trans_eq (mul_comm _ _)

theorem Branches.adaptive (h : Branches c u r a) (ha : 0 < a)
    (t : Targets d K c u p) (hr : 0 ≤ r) (small : r ≤ p)
    (n : ℕ) (lo : r^n ≤ b) (hi : a*b ≤ p^(n+1)) :
    ∃ k : ℕ, UnderCap c (copies u n) b k ∧ k * (a*b) ≤ p^(n+1) := by
  induction n generalizing b with
  | zero =>
    exact ⟨1,(t.copies 0).stop (by simpa only [pow_zero] using lo), by simpa using hi⟩
  | succ n ih =>
    by_cases done : p^(n+1) ≤ b
    · exact ⟨1,(t.copies _).stop done, by simpa only [Nat.cast_one,one_mul] using hi⟩
    obtain ⟨k,hk,le⟩ := h (copies u n) b (a*b) (p^(n+1)) (by
      intro s hs sr
      have pos := ha.trans_le hs
      have l : r^n ≤ b/s := (le_div_iff₀ pos).mpr
        ((mul_le_mul_of_nonneg_left sr (pow_nonneg hr n)).trans
          ((pow_succ r n).ge.trans lo))
      have h' : a*(b/s) ≤ p^(n+1) := by
        rw [← mul_div_assoc, div_le_iff₀ pos, mul_comm a, mul_comm (p^(n+1)) s]
        exact (mul_le_mul_of_nonneg_left hs ((pow_nonneg hr _).trans lo)).trans
          ((mul_comm b s).le.trans (mul_le_mul_of_nonneg_left (le_of_not_ge done) pos.le))
      obtain ⟨j,hj,w⟩ := ih l h'
      exact ⟨j,hj,branch_count pos w⟩)
    exact ⟨k,hk,le.trans ((mul_le_mul_of_nonneg_right small
      (pow_nonneg t.pos.le _)).trans_eq (pow_succ' _ _).symm)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
