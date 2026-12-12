import DeltaCircuitInteractive.BLRCharacters

namespace DeltaCircuit.Interactive.BLR

open Finset

variable {n : Nat}

/-- Unnormalized Walsh coefficients of the Boolean sign table. -/
def walsh (f : Cube n → Bool) (a : Cube n) : ℤ :=
  ∑ x, sign (f x) * character a x

theorem inversion (f : Cube n → Bool) (y : Cube n) :
    ∑ a, walsh f a * character a y = (Fintype.card (Cube n) : ℤ) * sign (f y) := by
  simp only [walsh, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, character_orthogonal]
  rw [sum_eq_single y]
  · simp [mul_comm]
  · intro x _ h
    simp [h]
  · exact fun h => (h (mem_univ _)).elim

/-- Move one transform to the other side, then apply inversion. -/
theorem parseval (f : Cube n → Bool) :
    ∑ a, walsh f a ^ 2 = (Fintype.card (Cube n) : ℤ) ^ 2 := by
  have expand (a : Cube n) :
      walsh f a ^ 2 = ∑ x, sign (f x) * (walsh f a * character a x) := by
    rw [sq]
    conv_lhs => rhs; unfold walsh
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [expand]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, inversion]
  have term (x : Cube n) :
      sign (f x) * ((Fintype.card (Cube n) : ℤ) * sign (f x)) = Fintype.card (Cube n) := by
    rw [mul_left_comm, sign_sq, mul_one]
  simp_rw [term]
  simp [sq]

/-- Each coefficient measures signed agreement with an explicit parity. -/
theorem walsh_distance (f : Cube n → Bool) (a : Cube n) :
    walsh f a = (Fintype.card (Cube n) : ℤ) - 2 * distance f (parity a) := by
  have term (x : Cube n) : sign (f x) * character a x =
      1 - 2 * (if f x = parity a x then (0 : ℤ) else 1) := by
    rw [← sign_parity]
    cases f x <;> cases parity a x <;> decide
  unfold walsh distance
  simp_rw [term]
  rw [sum_sub_distrib, ← Finset.mul_sum]
  simp

end DeltaCircuit.Interactive.BLR
