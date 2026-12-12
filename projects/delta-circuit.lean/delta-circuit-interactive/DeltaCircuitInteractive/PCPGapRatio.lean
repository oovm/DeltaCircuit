import DeltaCircuitInteractive.PCPRepetitionGap

namespace DeltaCircuit.Interactive.PCP

/-- Integer Bernoulli inequality, avoiding division and rounding. -/
theorem linear_power_bound (a t : ℕ) : (a + t) * a^t ≤ a * (a + 1)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have step : (a + (t + 1)) * a ≤ (a + t) * (a + 1) := by
      rw [← Nat.add_assoc, Nat.succ_mul, Nat.mul_succ]
      exact Nat.add_le_add_left (Nat.le_add_right _ _) _
    calc
      _ = ((a + (t + 1)) * a) * a^t := by rw [pow_succ', Nat.mul_assoc]
      _ ≤ ((a + t) * (a + 1)) * a^t := Nat.mul_le_mul_right _ step
      _ = ((a + t) * a^t) * (a + 1) := Nat.mul_right_comm _ _ _
      _ ≤ (a * (a + 1)^t) * (a + 1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

/-- The exponent depends on the rational gap and the desired factor,
not on the number of random tapes or the input length. -/
theorem factor_power {a b : ℕ} (h : a < b) (k : ℕ) :
    k * a^(a*k + 1) < b^(a*k + 1) := by
  cases a with
  | zero => simpa using h
  | succ n =>
    let a := n + 1
    let t := a*k + 1
    have less : a*k < a + t := by unfold t; omega
    have pos : 0 < a^t := Nat.pow_pos (Nat.succ_pos n)
    have more : a * (k * a^t) < a * b^t := by
      rw [← Nat.mul_assoc]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right less pos)
        ((linear_power_bound a t).trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_left h t)))
    exact Nat.lt_of_mul_lt_mul_left more

/-- Soundness s and completeness c may grow with the input, but
their ratio is bounded by the same a/b at every length. -/
theorem amplify_ratio {a b c s : ℕ} (h : a < b) (positive : 0 < c)
    (ratio : b*s ≤ a*c) (k : ℕ) :
    k * s^(a*k + 1) < c^(a*k + 1) := by
  let t := a*k + 1
  have lift : b^t * s^t ≤ a^t * c^t := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left ratio _
  have strict : b^t * (k * s^t) < b^t * c^t := by
    rw [Nat.mul_left_comm]
    refine lt_of_le_of_lt (Nat.mul_le_mul_left k lift) ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (factor_power h k) (Nat.pow_pos positive)
  exact Nat.lt_of_mul_lt_mul_left strict

end DeltaCircuit.Interactive.PCP
