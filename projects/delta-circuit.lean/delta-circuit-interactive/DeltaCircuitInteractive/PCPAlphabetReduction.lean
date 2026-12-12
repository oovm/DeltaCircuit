import DeltaCircuitInteractive.PCPLabelLoss

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet

open BLR

abbrev Address (V R : Type) (q : ℕ) := Composition.Address (V × Cube q) R (q*q)
abbrev Tapes (R : Type) (q : ℕ) := Composition.Tapes R (q*q) (q*q) 2 (2 * 2^q)

def reduce (V R : Type) (q : ℕ) :
    Strategy (Instance V R q) (Address V R q) (Tapes R q) 9 where
  plan E := (Composition.nine _ _ _ _ _ _).plan (blocks E)
  read E := (Composition.nine _ _ _ _ _ _).read (blocks E)
  bound E := (Composition.nine _ _ _ _ _ _).bound (blocks E)

variable {V R : Type} {q : ℕ}

theorem query_count (E : Instance V R q) (s : Tapes R q) :
    ((reduce V R q).plan E s).cost = 9 := rfl

variable [Fintype R]

theorem address_count (V R : Type) [Fintype V] [Fintype R] (q : ℕ) :
    Fintype.card (Address V R q) =
      Fintype.card V * 2^q + Fintype.card R * 2^(q*q) := by
  rw [Composition.address_count, Fintype.card_prod]
  simp

theorem tape_count (R : Type) [Fintype R] (q : ℕ) :
    Fintype.card (Tapes R q) = Fintype.card R * 2^(3 + q + 4*(q*q)) := by
  rw [Composition.tape_count]
  have e : 3 + q + 4*(q*q) = 1 + q + (2 + q*q + q*q + q*q + q*q) := by omega
  rw [e, pow_add 2 (1+q), pow_add 2 1 q, pow_one, Nat.mul_assoc]

theorem complete (V R : Type) [Fintype R] (q : ℕ) :
    (reduce V R q).verifier.Complete Sat (Fintype.card (Tapes R q)) := by
  intro E sat
  exact Composition.complete _ _ _ _ _ _ (blocks E) (fits E sat)

/-- The loss is independent of the number of labels; only the sizes
of the local code and tape space depend on q. -/
theorem reject [NeZero q] (E : Instance V R q) {a b : ℕ} (far : Far E a b)
    (p : Address V R q → Bool) :
    a * Fintype.card (Tapes R q) ≤ 192*b * (reduce V R q).verifier.rejected E p := by
  have h := Composition.robust_reject (blocks E) (robust E far) p
  rw [← Nat.mul_assoc 24 8] at h
  exact h

theorem sound (V R : Type) [Fintype R] (q a b : ℕ) [NeZero q] (hb : 0 < b) :
    (reduce V R q).verifier.Sound (fun E => Far E a b)
      ((192*b-a) * Fintype.card (Tapes R q) / (192*b)) := by
  intro E far p
  have h := Composition.robust_sound _ _ _ _ _ _ a (8*b) (by omega) (blocks E) (robust E far) p
  rw [← Nat.mul_assoc 24 8] at h
  exact h

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet
