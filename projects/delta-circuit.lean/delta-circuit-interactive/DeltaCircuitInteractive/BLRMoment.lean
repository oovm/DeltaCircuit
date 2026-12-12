import DeltaCircuitInteractive.BLRWalsh

namespace DeltaCircuit.Interactive.BLR

open Finset

variable {n : Nat}

private theorem cube_expand (f : Cube n → Bool) (a : Cube n) :
    walsh f a ^ 3 = ∑ x, ∑ t, sign (f x) * sign (f t) *
      (walsh f a * character a (shift x t)) := by
  rw [pow_succ, sq]
  conv_lhs => lhs; unfold walsh
  rw [Finset.sum_mul, Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [character_shift]
  ac_rfl

/-- +1 for a valid response and -1 for a rejected response. -/
private theorem test_sign (f : Cube n → Bool) (x t : Cube n) :
    sign (f x) * sign (f t) * sign (f (shift x t)) =
      1 - 2 * (if accepts f x t then (0 : ℤ) else 1) := by
  unfold accepts delta
  cases f x <;> cases f t <;> cases f (shift x t) <;> decide

theorem signed_trials (f : Cube n → Bool) :
    (∑ x, ∑ t, sign (f x) * sign (f t) * sign (f (shift x t))) =
      (Fintype.card (Cube n) : ℤ) ^ 2 - 2 * rejects f := by
  simp_rw [test_sign, sum_sub_distrib, ← Finset.mul_sum]
  simp [rejects, sq]

/-- All ordered pairs are counted, including coincident queries. -/
theorem cubic_moment (f : Cube n → Bool) :
    ∑ a, walsh f a ^ 3 = (Fintype.card (Cube n) : ℤ) *
      ((Fintype.card (Cube n) : ℤ) ^ 2 - 2 * rejects f) := by
  rw [← signed_trials]
  simp_rw [cube_expand]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum, inversion, mul_left_comm]

end DeltaCircuit.Interactive.BLR
