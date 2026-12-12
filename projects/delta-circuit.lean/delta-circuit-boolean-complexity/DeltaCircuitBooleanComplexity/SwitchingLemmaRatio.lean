import DeltaCircuitBooleanComplexity.SwitchingLemmaBound

namespace DeltaCircuit.BooleanComplexity

variable {n ℓ d w : Nat}

/-- Each step from k + 1 down to k costs at most ℓ / (n - ℓ). -/
theorem switching_choose_bound (n ℓ d : Nat) (hd : d ≤ ℓ) :
    n.choose (ℓ - d) * (n - ℓ) ^ d ≤ n.choose ℓ * ℓ ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    let k := ℓ - (d + 1)
    have kdef : k + 1 = ℓ - d := by unfold k; omega
    have step : n.choose k * (n - ℓ) ≤ n.choose (ℓ - d) * ℓ := by
      calc
        _ ≤ n.choose k * (n - k) := Nat.mul_le_mul_left _ (by omega)
        _ = n.choose (k + 1) * (k + 1) := (Nat.choose_succ_right_eq n k).symm
        _ ≤ _ := by rw [kdef]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    calc
      _ = (n.choose k * (n - ℓ)) * (n - ℓ) ^ d := by rw [pow_succ', Nat.mul_assoc]
      _ ≤ (n.choose (ℓ - d) * ℓ) * (n - ℓ) ^ d := Nat.mul_le_mul_right _ step
      _ = n.choose (ℓ - d) * (n - ℓ) ^ d * ℓ := by ac_rfl
      _ ≤ n.choose ℓ * ℓ ^ d * ℓ := Nat.mul_le_mul_right _ (ih (by omega))
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

/-- Uniform over canonical restrictions leaving exactly ℓ variables free.
The probability inequality is cross-multiplied to avoid rounding. -/
theorem switching_lemma (dnf : Dnf n) (width : ∀ t ∈ dnf, t.length ≤ w)
    (nodup : dnf.TermsNodup) (hd : d ≤ ℓ) (hn : ℓ < n) :
    Fintype.card (BadFamily dnf ℓ d) * (n - ℓ) ^ d ≤
      Fintype.card (CanonicalFamily n ℓ) * (8 * w * ℓ) ^ d := by
  have exp : n - (ℓ - d) = (n - ℓ) + d := by omega
  have factor : 8 * w * ℓ = ℓ * (2 * (4 * w)) := by
    rw [Nat.mul_comm _ ℓ, ← Nat.mul_assoc 2 4]
  rw [RandomRestriction.card_canonicalFamily]
  calc
    _ ≤ n.choose (ℓ - d) * 2 ^ (n - (ℓ - d)) * (4 * w) ^ d * (n - ℓ) ^ d :=
      Nat.mul_le_mul_right _ (bad_family_card_le dnf width nodup ℓ d)
    _ = (n.choose (ℓ - d) * (n - ℓ) ^ d) * (2 ^ (n - ℓ) * (2 ^ d * (4 * w) ^ d)) := by
      rw [exp, pow_add]
      ac_rfl
    _ ≤ (n.choose ℓ * ℓ ^ d) * (2 ^ (n - ℓ) * (2 ^ d * (4 * w) ^ d)) :=
      Nat.mul_le_mul_right _ (switching_choose_bound n ℓ d hd)
    _ = _ := by
      rw [factor, mul_pow ℓ, mul_pow 2]
      rw [Nat.mul_assoc (n.choose ℓ) (ℓ ^ d), Nat.mul_left_comm (ℓ ^ d) (2 ^ (n - ℓ)),
        Nat.mul_assoc (n.choose ℓ) (2 ^ (n - ℓ))]

end DeltaCircuit.BooleanComplexity
