import DeltaCircuitInteractive.PCP
import DeltaCircuitInteractive.BLRProbe
import Mathlib.Data.Fintype.Prod

namespace DeltaCircuit.Interactive.PCP

open BLR

variable {n : Nat}

/-- The proof table itself is tested here; there is no external language input. -/
def linearity (n : Nat) : Verifier Unit (Cube n) (Cube n × Cube n) 3 where
  accept _ seed w := accepts w seed.1 seed.2
  budget _ seed := trial_computes seed.1 seed.2

theorem linearity_tapes (n : Nat) :
    Fintype.card (Cube n × Cube n) = 2 ^ (n+n) := by
  simp [pow_add]

theorem linearity_rejected (w : Cube n → Bool) :
    (linearity n).rejected () w = rejects w := by
  unfold Verifier.rejected
  rw [Fintype.sum_prod_type]
  rfl

theorem linearity_partition (w : Cube n → Bool) :
    (linearity n).accepted () w + rejects w = 2 ^ (n+n) := by
  rw [← linearity_rejected, Verifier.partition, linearity_tapes]

theorem linearity_perfect (w : Cube n → Bool) :
    (linearity n).accepted () w = 2 ^ (n+n) ↔ Linear w := by
  have h := linearity_partition w
  rw [← rejects_zero_iff]
  omega

/-- One proof is fixed before counting all tapes. The acceptance deficit
is measured relative to that same proof, not to a tape-dependent witness. -/
theorem linearity_far (w : Cube n → Bool) (d : ℕ)
    (far : ∀ g, Linear g → d ≤ distance w g) :
    (linearity n).accepted () w + 2^n * d ≤ 2 ^ (n+n) := by
  obtain ⟨g, hg, h⟩ := soundness w
  have lower := (Nat.mul_le_mul_left _ (far g hg)).trans h
  have card : Fintype.card (Cube n) = 2^n := by simp
  rw [card] at lower
  exact (Nat.add_le_add_left lower _).trans_eq (linearity_partition w)

/-- Starting from a linear table, the number of changed decisions equals the
rejection count after corruption; the arbitrary-table case only has bounds. -/
theorem linearity_flips (w dw : Cube n → Bool) (hw : Linear w) :
    (linearity n).flips () w dw = rejects (Verifier.change w dw) := by
  rw [← linearity_rejected]
  unfold Verifier.flips Verifier.rejected Verifier.response
  refine Finset.sum_congr rfl fun r _ => ?_
  have ha : (linearity n).accept () r w = true :=
    (accepts_iff w r.1 r.2).mpr (hw r.1 r.2)
  rw [ha]
  cases (linearity n).accept () r (Verifier.change w dw) <;> rfl

end DeltaCircuit.Interactive.PCP
