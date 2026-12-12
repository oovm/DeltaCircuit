import DeltaCircuitBooleanComplexity.ModPrimeSliceBound

namespace DeltaCircuit.BooleanComplexity.ModPrime

/-- Scale the counterexample length, not the number of trials. The scaling
absorbs the fixed prime and preserves the gap against every polynomial. -/
theorem majority_budget_gap (p : Nat) [Fact p.Prime] (r a k N : Nat) :
    ∃ m t : Nat, N ≤ 2*m ∧ 1 ≤ t ∧
      2 * (t * (p-1)) ^ r * (t * (p-1)) ^ r ≤ m ∧
      a * (2*m) ^ k * (2 * (2*m + 1)) < p ^ t := by
  have hp : p.Prime := Fact.out
  have h : 0 < p-1 := by have := hp.two_le; omega
  let b := 2 * (p-1)^r * (p-1)^r
  have hb : 0 < b := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos h)) (Nat.pow_pos h)
  let A := 4 * a * (2*b)^(k+1)
  obtain ⟨u, t, hu, ht, big, gap⟩ := parity_budget_gap (r+r) A (k+1) (N+1)
  have u_le : u ≤ b*u := Nat.le_mul_of_pos_left _ hb
  refine ⟨b*u, t, by omega, by omega, ?_, ?_⟩
  · have ht' : t ^ r * t ^ r ≤ u := by
      rw [← pow_add]
      exact (Nat.pow_le_pow_left (by omega : t ≤ 16*t+1) (r+r)).trans
        ((Nat.le_mul_of_pos_left _ (by omega : 0 < t)).trans big)
    calc
      _ = b * (t ^ r * t ^ r) := by unfold b; rw [mul_pow]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left b ht'
  · have hn : 0 < 2 * (b*u) := by omega
    calc
      _ ≤ a * (2*(b*u)) ^ k * (4 * (2*(b*u))) := Nat.mul_le_mul_left _ (by omega)
      _ = A * u ^ (k+1) := by
        unfold A
        rw [← mul_assoc 2 b u, pow_succ, pow_succ, mul_pow]
        ac_rfl
      _ ≤ u + A * u ^ (k+1) := Nat.le_add_left _ _
      _ < 2 ^ t := gap
      _ ≤ _ := Nat.pow_le_pow_left hp.two_le t

/-- Nonuniform AC⁰[p] cannot compute strict majority, for any fixed prime p. -/
theorem majority_not_in_ac0_mod (p : Nat) [Fact p.Prime] :
    ¬ InAC0Mod p majority := by
  rintro ⟨r, a, k, N, family⟩
  obtain ⟨m, t, hn, ht, room, gap⟩ := majority_budget_gap p r a k N
  obtain ⟨c, inputs, ⟨g⟩, depth, size, port, computes⟩ := family (2*m) hn
  have hp : p.Prime := Fact.out
  have pos : 0 < t * (p-1) := Nat.mul_pos ht (by have := hp.two_le; omega)
  have degree := Nat.pow_le_pow_right pos depth
  have lower := g.majority_size port computes inputs ht
    ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 degree) degree).trans room)
  rw [inputs] at lower
  exact gap.not_ge (lower.trans (Nat.mul_le_mul_right _ size))

end DeltaCircuit.BooleanComplexity.ModPrime
