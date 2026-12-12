import DeltaCircuitBooleanComplexity.ModFace
import DeltaCircuitBooleanComplexity.Ac0Asymptotic

namespace DeltaCircuit.BooleanComplexity

open ModPrime

/-- The target uses the same port multiplicities and the same zero residue
as the exact modulus gate. Primality is not needed in the switching argument. -/
def modFamily (q n : Nat) : BooleanFn n := modGate q

theorem mod_circuit_lower_bound {q d r : Nat} (hq : 2 ≤ q) (hd : q ≤ d)
    (c : BoolCircuit) (gates : DeMorganCircuit c) (port : Fin c.outputs.length)
    (computes : ComputesAt c port (modFamily q c.inputs)) (depth : c.depth ≤ r)
    (room : d * (16 * d + 1) ^ r ≤ c.inputs) :
    2 ^ d ≤ c.inputs + c.size :=
  face_sensitive_circuit_lower_bound c gates port _ computes
    (mod_face_sensitive hq hd) depth (hq.trans hd) room

/-- Force the surviving dimension past any prescribed threshold by
increasing the minimum input length in the existing circuit budget gap. -/
theorem mod_budget_gap (q r a k N : Nat) :
    ∃ n d : Nat, N ≤ n ∧ q ≤ d ∧ d * (16 * d + 1) ^ r ≤ n ∧
      n + a * n ^ k < 2 ^ d := by
  obtain ⟨n, d, hn, _, room, gap⟩ := parity_budget_gap r a k (max N (2 ^ q))
  have huge : 2 ^ q < 2 ^ d := lt_of_le_of_lt
    ((le_max_right N _).trans (hn.trans (Nat.le_add_right _ _))) gap
  exact ⟨n, d, (le_max_left _ _).trans hn,
    ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp huge).le, room, gap⟩

theorem mod_not_in_ac0 (q : Nat) (hq : 2 ≤ q) : ¬ InAC0 (modFamily q) := by
  rintro ⟨r, a, k, N, family⟩
  obtain ⟨n, d, hn, hd, room, gap⟩ := mod_budget_gap q r a k N
  obtain ⟨c, inputs, gates, depth, size, port, computes⟩ := family n hn
  have bound := mod_circuit_lower_bound hq hd c gates port computes depth (inputs.symm ▸ room)
  rw [inputs] at bound
  exact gap.not_ge (bound.trans (Nat.add_le_add_left size n))

end DeltaCircuit.BooleanComplexity
