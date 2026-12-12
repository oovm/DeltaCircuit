import DeltaCircuitInteractive.BLRSoundness

namespace DeltaCircuit.Interactive.BLR

open Finset

variable {n : Nat}

private theorem trial_bound (f g : Cube n → Bool) (hg : Linear g) (x t : Cube n) :
    (if accepts f x t then 0 else 1 : ℕ) ≤
      (if f x = g x then 0 else 1) + (if f t = g t then 0 else 1) +
      (if f (shift x t) = g (shift x t) then 0 else 1) := by
  by_cases hx : f x = g x
  · by_cases ht : f t = g t
    · by_cases hs : f (shift x t) = g (shift x t)
      · have ok : accepts f x t = true := (accepts_iff f x t).mpr (by rw [hx, ht, hs, hg x t])
        simp [ok]
      · simp only [ite_eq_right hs]
        split_ifs <;> omega
    · simp only [ite_eq_right ht]
      split_ifs <;> omega
  · simp only [ite_eq_right hx]
    split_ifs <;> omega

/-- Translation is a permutation on each fixed row, even though the
three queries in a trial are not mutually independent. -/
theorem rejects_le (f g : Cube n → Bool) (hg : Linear g) :
    rejects f ≤ 3 * (Fintype.card (Cube n) * distance f g) := by
  let e (x : Cube n) : ℕ := if f x = g x then 0 else 1
  have row (x : Cube n) : ∑ t, e (shift x t) = distance f g := by
    have comm (t : Cube n) : shift x t = shift t x := by
      funext i
      unfold shift
      cases x i <;> cases t i <;> rfl
    simp_rw [comm]
    exact Equiv.sum_comp (translate x) e
  calc
    rejects f ≤ ∑ x, ∑ t, (e x + e t + e (shift x t)) :=
      sum_le_sum fun x _ => sum_le_sum fun t _ => trial_bound f g hg x t
    _ = _ := by
      have he : ∑ x, e x = distance f g := rfl
      have single (a : ℕ) : (∑ _ : Cube n, a) = Fintype.card (Cube n) * a := by simp
      simp_rw [sum_add_distrib, row, he, single]
      rw [← Finset.mul_sum, he]
      ring

/-- Two-sided BLR bound with respect to the same closest linear function.
All quantities are integer counts; divide by the number of ordered pairs. -/
theorem two_sided (f : Cube n → Bool) :
    ∃ g : Cube n → Bool, Linear g ∧
      (∀ h, Linear h → distance f g ≤ distance f h) ∧
      Fintype.card (Cube n) * distance f g ≤ rejects f ∧
      rejects f ≤ 3 * (Fintype.card (Cube n) * distance f g) := by
  obtain ⟨a, closest, lower⟩ := best_parity f
  refine ⟨parity a, parity_linear a, ?_, lower, rejects_le f _ (parity_linear a)⟩
  intro h hh
  obtain ⟨b, rfl⟩ := (linear_iff_parity h).mp hh
  exact closest b

end DeltaCircuit.Interactive.BLR
