import DeltaCircuitInteractive.PCPCoinBlocks

namespace DeltaCircuit.Interactive.PCP.Coins

open BLR Hadamard.Alphabet Finset

variable {X A R : Type} {q m : ℕ}

def rounds (b l : ℕ) := (2*b-1)*l

private theorem half {a s n : ℕ} (ha : 0 < a) (h : (a+1)*s ≤ a*n) :
    2 * s^a ≤ n^a := by
  have bernoulli : 2 * a^a ≤ (a+1)^a := by
    apply Nat.le_of_mul_le_mul_left _ ha
    rw [← Nat.mul_assoc, Nat.mul_two]
    exact linear_power_bound a a
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := a) (Nat.succ_pos a))
  calc
    _ = 2 * ((a+1)*s)^a := by rw [mul_pow, Nat.mul_left_comm]
    _ ≤ 2 * (a*n)^a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = 2 * a^a * n^a := by rw [mul_pow, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ bernoulli

variable [Fintype R] (P : Strategy X A R q) (e : R ≃ Fin m)

theorem sound (hm : 0 < m) (x : X) (w : A → Bool) {b : ℕ} (hb : 0 < b)
    (far : Fintype.card R ≤ b * P.verifier.rejected x w) (l : ℕ) :
    2^l * (run P e (rounds b l)).verifier.accepted x w ≤ 2^(rounds b l * bits m) := by
  have bound := acceptance_bound P e hm x w far
  have one : 2 * (sample P e).verifier.accepted x w ^ (2*b-1) ≤ (2^bits m)^(2*b-1) :=
    half (by omega) (by rw [show 2*b-1+1 = 2*b by omega]; exact bound)
  rw [run_score, Nat.mul_comm (rounds b l), pow_mul, rounds, pow_mul, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left one l

omit [Fintype R] in
theorem budget {C n d : ℕ} (h : m ≤ C * n^d) (b l : ℕ) :
    rounds b l * bits m ≤ rounds b l * (bits C + d * bits n) :=
  Nat.mul_le_mul_left _ (bit_budget h)

end DeltaCircuit.Interactive.PCP.Coins
