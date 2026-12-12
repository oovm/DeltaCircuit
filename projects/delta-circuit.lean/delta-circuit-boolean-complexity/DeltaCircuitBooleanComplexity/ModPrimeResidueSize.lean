import DeltaCircuitBooleanComplexity.ModPrimeResidueBound
import DeltaCircuitBooleanComplexity.ModPrimeSliceBound

namespace DeltaCircuit.BooleanComplexity.ModPrime

variable {p q m t : Nat} [Fact p.Prime] {c : BoolCircuit}

omit [Fact p.Prime] in
/-- Charge the extra q-1 suffix bits only when comparing the two cube sizes. -/
theorem residue_size_of_counts {e s D : Nat} (hq : 2 ≤ q) (pos : 0 < m)
    (room : 2*D*D ≤ m) (lower : (2*m).choose (m-D) ≤ e)
    (upper : e * p^t ≤ s * 2^(2*m+(q-1))) :
    p^t ≤ s * (2^q * (2*m+1)) := by
  have frac := (slice_fraction m D pos room).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 lower))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(2*m) by positivity)
  calc
    _ ≤ (2*m+1) * (2*e) * p^t := Nat.mul_le_mul_right _ frac
    _ = (2*m+1) * (2 * (e * p^t)) := by ac_rfl
    _ ≤ (2*m+1) * (2 * (s * 2^(2*m+(q-1)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 upper)
    _ = _ := by
      rw [pow_add, show 2^q = 2^(q-1) * (2 : Nat) by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      ac_rfl

theorem Basis.residue_size (g : Basis p c) (port : Fin c.outputs.length)
    (hq : 2 ≤ q) (diff : ¬ p ∣ q) (computes : ComputesAt c port (modFamily q c.inputs))
    (inputs : c.inputs = 2*m+(q-1)) (ht : 1 ≤ t)
    (room : 2 * (t * (p-1)) ^ c.depth * (t * (p-1)) ^ c.depth ≤ m) :
    p^t ≤ c.size * (2^q * (2*m+1)) := by
  obtain ⟨P, deg, upper⟩ := g.approximation port _ computes ht
  let D := (t * (p-1)) ^ c.depth
  have hp : p.Prime := Fact.out
  have dpos : 0 < D := Nat.pow_pos (Nat.mul_pos ht (by have := hp.two_le; omega))
  have le : D ≤ m := (Nat.le_mul_of_pos_left D (show 0 < 2*D by omega)).trans room
  have bound (n : Nat) (hn : n = 2*m+(q-1)) (Q : Poly p (Fin n)) (h : Q.totalDegree ≤ D) :
      (2*m).choose (m-D) ≤ errors (modFamily q n) Q := by
    subst n
    exact residue_errors hq diff Q (by omega)
  have lower := bound _ inputs P deg
  have upper' := upper.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide : 0 < 2) inputs.le))
  exact residue_size_of_counts hq (dpos.trans_le le) room lower upper'

end DeltaCircuit.BooleanComplexity.ModPrime
