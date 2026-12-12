import DeltaCircuitBooleanComplexity.ModPrimeResidueSize
import DeltaCircuitBooleanComplexity.ModPrimeNonmembership

namespace DeltaCircuit.BooleanComplexity.ModPrime

/-- Absorb the suffix length and the number of possible suffixes in the
coefficient of the existing exponential-versus-polynomial budget lemma. -/
theorem residue_budget_gap (p : Nat) [Fact p.Prime] (q h a k N : Nat) :
    ∃ m t : Nat, N ≤ 2*m+(q-1) ∧ 1 ≤ t ∧
      2 * (t * (p-1)) ^ h * (t * (p-1)) ^ h ≤ m ∧
      a * (2*m+(q-1)) ^ k * (2^q * (2*m+1)) < p ^ t := by
  obtain ⟨m, t, hn, ht, room, gap⟩ :=
    majority_budget_gap p h (a * 2^k * 2^q) k (N+q)
  refine ⟨m, t, by omega, ht, room, lt_of_le_of_lt ?_ gap⟩
  calc
    _ ≤ a * (2 * (2*m)) ^ k * (2^q * (2*m+1)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k))
    _ = a * 2^k * 2^q * (2*m)^k * (2*m+1) := by rw [mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- A fixed modulus q not divisible by the characteristic p cannot be
computed by nonuniform polynomial-size constant-depth MOD-p circuits. -/
theorem mod_not_in_ac0_mod (p : Nat) [Fact p.Prime] (q : Nat) (hq : 2 ≤ q)
    (diff : ¬ p ∣ q) : ¬ InAC0Mod p (modFamily q) := by
  rintro ⟨h, a, k, N, family⟩
  obtain ⟨m, t, hn, ht, room, gap⟩ := residue_budget_gap p q h a k N
  obtain ⟨c, inputs, ⟨g⟩, depth, size, port, computes⟩ := family _ hn
  have hp : p.Prime := Fact.out
  have pos : 0 < t * (p-1) := Nat.mul_pos ht (by have := hp.two_le; omega)
  have degree := Nat.pow_le_pow_right pos depth
  have lower := g.residue_size port hq diff computes inputs ht
    ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 degree) degree).trans room)
  exact gap.not_ge (lower.trans (Nat.mul_le_mul_right _ size))

end DeltaCircuit.BooleanComplexity.ModPrime
