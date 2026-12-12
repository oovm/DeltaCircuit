import DeltaCircuitInteractive.BLRMoment
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace DeltaCircuit.Interactive.BLR

open Finset

variable {n : Nat}

private theorem moment_bound {N d R : ℤ} (pos : 0 < N)
    (h : N * (N^2 - 2*R) ≤ (N - 2*d) * N^2) : N*d ≤ R := by
  have bound : N^2 - 2*R ≤ N^2 - 2*(N*d) := by
    apply le_of_mul_le_mul_left _ pos
    exact h.trans_eq (by ring)
  omega

/-- The largest signed Walsh coefficient picks a closest parity.
No positivity hypothesis on the coefficient or small-error promise is needed. -/
theorem best_parity (f : Cube n → Bool) :
    ∃ a : Cube n, (∀ b, distance f (parity a) ≤ distance f (parity b)) ∧
      Fintype.card (Cube n) * distance f (parity a) ≤ rejects f := by
  obtain ⟨a, _, top⟩ := exists_max_image univ (walsh f) univ_nonempty
  refine ⟨a, ?_, ?_⟩
  · intro b
    have h := top b (mem_univ b)
    rw [walsh_distance, walsh_distance] at h
    omega
  · have h : ∑ b, walsh f b ^ 3 ≤ walsh f a * ∑ b, walsh f b ^ 2 := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun b hb => ?_
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right (top b hb) (sq_nonneg _)
    rw [cubic_moment, parseval, walsh_distance] at h
    have pos : (0 : ℤ) < Fintype.card (Cube n) := by exact_mod_cast Fintype.card_pos
    exact_mod_cast moment_bound pos h

/-- BLR soundness in counts: distance / N ≤ rejects / N². -/
theorem soundness (f : Cube n → Bool) :
    ∃ g : Cube n → Bool, Linear g ∧ Fintype.card (Cube n) * distance f g ≤ rejects f := by
  obtain ⟨a, _, bound⟩ := best_parity f
  exact ⟨parity a, parity_linear a, bound⟩

theorem distance_zero_iff (f g : Cube n → Bool) : distance f g = 0 ↔ f = g := by
  simp [distance, funext_iff]

theorem linear_iff_parity (f : Cube n → Bool) : Linear f ↔ ∃ a, f = parity a := by
  constructor
  · intro hf
    obtain ⟨a, _, h⟩ := best_parity f
    rw [(rejects_zero_iff f).mpr hf, Nat.le_zero, mul_eq_zero] at h
    exact ⟨a, (distance_zero_iff _ _).mp (h.resolve_left Fintype.card_pos.ne')⟩
  · rintro ⟨a, rfl⟩
    exact parity_linear a

end DeltaCircuit.Interactive.BLR
