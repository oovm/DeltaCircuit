import DeltaCircuitInteractive.PCPRepetitionCount

namespace DeltaCircuit.Interactive.PCP.Strategy

variable {X A R : Type} {q t : ℕ} [Fintype R] (P : Strategy X A R q)

/-- Positive powers are order embeddings, so both thresholds are exact. -/
theorem amplify_gap (ht : t ≠ 0) (yes no : X → Prop) (c s : ℕ) :
    ((P.amplify t).verifier.Complete yes (c^t) ∧
      (P.amplify t).verifier.Sound no (s^t)) ↔
      (P.verifier.Complete yes c ∧ P.verifier.Sound no s) := by
  simp only [Verifier.Complete, Verifier.Sound, amplify_accepted, Nat.pow_le_pow_iff_left ht]

theorem perfect_repetition (ht : t ≠ 0) (yes no : X → Prop) (s : ℕ) :
    ((P.amplify t).verifier.Complete yes (Fintype.card (Fin t → R)) ∧
      (P.amplify t).verifier.Sound no (s^t)) ↔
      (P.verifier.Complete yes (Fintype.card R) ∧ P.verifier.Sound no s) := by
  rw [tuple_card, P.amplify_gap ht]

/-- Integer form of error reduction: an error at most a/b becomes
at most (a/b)^t, without dividing by a possibly zero tape count. -/
theorem amplify_fraction (t : ℕ) (no : X → Prop) (a b : ℕ)
    (sound : ∀ x, no x → ∀ w, b * P.verifier.accepted x w ≤ a * Fintype.card R) :
    ∀ x, no x → ∀ w, b^t * (P.amplify t).verifier.accepted x w ≤
      a^t * Fintype.card (Fin t → R) := by
  intro x hx w
  rw [amplify_accepted, tuple_card, ← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left (sound x hx w) t

end DeltaCircuit.Interactive.PCP.Strategy
