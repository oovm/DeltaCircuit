import DeltaCircuitAlgebraicComplexity.ValiantScaleGap

/-! A linear bound in the subtree size holds for all scales at once,
even when the two testing leaves depend on the projection direction. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement
open Mixed

theorem round_four (b : ℕ) (pos : 0 < b) : ∃ r : ℕ, b ≤ 4^r ∧ 4^r ≤ 4*b := by
  have large : ∃ j : ℕ, b ≤ 4^j := ⟨b, (Nat.lt_pow_self (by decide : 1 < 4)).le⟩
  refine ⟨Nat.find large, Nat.find_spec large, ?_⟩
  generalize eq : Nat.find large = r
  cases r with
  | zero => simp; omega
  | succ r =>
    have prev : ¬ b ≤ 4^r := Nat.find_min large (show r < Nat.find large by omega)
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (by omega)

namespace Frame

variable {Ω : Type} [Fintype Ω] (P : Frame Ω) {s t : Profile ℕ}

theorem subtree_gap (d n : ℕ) (h : Profile.Below t s) (nd : s.slots.Nodup)
    (x y : Ω → ℕ) (hx : ∀ ω, x ω ∈ t.slots) (hy : ∀ ω, y ω ∈ t.slots) :
    P.gap d (site s n) x y ≤ 16 * t.leaves := by
  have pos (a : Profile ℕ) : 0 < a.leaves := by
    induction a with
    | tip => exact Nat.zero_lt_one
    | node _ _ _ l r => rw [Profile.leaves]; omega
  obtain ⟨r, big, tight⟩ := round_four t.leaves (pos t)
  have fine (m : ℕ) (le : m ≤ r) : P.gap d (site s m) x y ≤ 16 * t.leaves := by
    have mono : (2:ℝ)^m ≤ 2^r := pow_le_pow_right₀ (by norm_num) le
    have bound : (4:ℝ)^r ≤ 4 * t.leaves := by exact_mod_cast tight
    calc
      _ ≤ 4 * (2:ℝ)^r * (2^m - 1) := P.fine_gap d h nd x y hx hy big m le
      _ ≤ 4 * (2:ℝ)^r * 2^r := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 * (4:ℝ)^r := by rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ _ := by linarith
  induction n with
  | zero => exact fine _ (Nat.zero_le _)
  | succ n ih =>
    by_cases small : n+1 ≤ r
    · exact fine _ small
    · have le : t.leaves ≤ 4^n :=
        big.trans (Nat.pow_le_pow_right (by decide) (by omega))
      rw [P.coarse_zero d h nd x y hx hy le]
      exact ih

end Frame
end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement
