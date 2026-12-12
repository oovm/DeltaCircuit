import DeltaCircuitInteractive.PCPExpansionOverlay

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion

open Finset

variable {V R : Type} {q : ℕ} [Fintype R]

theorem normalized_size (R : Type) [Fintype R] :
    Fintype.card (Port R × Fin 17) = Fintype.card R * 34 := by
  simp only [Port, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

/-- The global checks cost eight extra ports but no extra violations.
Use the unnormalized decoder estimate to avoid another rounding loss. -/
theorem normalize [Fintype V] [NeZero q] (E : Instance V R q) :
    ∃ H : Regular (Port R) 17 q, CutBound H.step 16 ∧
      (Sat H.graph ↔ Sat E) ∧
      (∀ f, ∃ g, violated E g ≤ 16 * violated H.graph f) ∧
      ∀ a b, Far E a b → Far H.graph a (b * 544) := by
  obtain ⟨G, sat, repair, _⟩ := regularize E
  obtain ⟨p, cut⟩ := exists_cut (Port R)
  refine ⟨overlay G p, overlay_expands G cut, (overlay_iff G p).trans sat, ?_, ?_⟩
  · intro f
    rw [overlay_score]
    exact repair f
  · intro a b far f
    obtain ⟨g, hg⟩ := repair f
    rw [normalized_size, overlay_score, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right 34 ((far g).trans (Nat.mul_le_mul_left b hg))).trans_eq
      (by ring)

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion
