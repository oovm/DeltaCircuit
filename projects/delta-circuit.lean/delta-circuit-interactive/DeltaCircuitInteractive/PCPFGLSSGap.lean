import DeltaCircuitInteractive.PCPFGLSSScore

namespace DeltaCircuit.Interactive.PCP.Verifier

open scoped Classical

variable {X A R : Type} {q : ℕ} [Fintype R] (V : Verifier X A R q)

/-- A graph optimum that is attained and bounds the score of every table
transports both quantifiers, including on empty yes or no sets. -/
theorem gap_of_optimum (m : X → ℕ)
    (upper : ∀ x w, V.accepted x w ≤ m x)
    (attain : ∀ x, ∃ w, V.accepted x w = m x)
    (yes no : X → Prop) (c s : ℕ) :
    (V.Complete yes c ∧ V.Sound no s) ↔
      (∀ x, yes x → c ≤ m x) ∧ (∀ x, no x → m x ≤ s) := by
  constructor
  · rintro ⟨hc, hs⟩
    constructor
    · intro x hx
      obtain ⟨w, hw⟩ := hc x hx
      exact hw.trans (upper x w)
    · intro x hx
      obtain ⟨w, hw⟩ := attain x
      exact hw ▸ hs x hx w
  · rintro ⟨hc, hs⟩
    constructor
    · intro x hx
      obtain ⟨w, hw⟩ := attain x
      exact ⟨w, hw.symm ▸ hc x hx⟩
    · exact fun x hx w => (upper x w).trans (hs x hx)

/-- The construction through fixed scopes pays for all possible addresses. -/
theorem constraint_graph_bound (x : X) :
    Fintype.card (FGLSS.Vertex (V.constraints x)) ≤ Fintype.card R * 2^(2^q - 1) :=
  FGLSS.vertex_bound _

theorem constraint_graph_gap (yes no : X → Prop) (c s : ℕ) :
    (V.Complete yes c ∧ V.Sound no s) ↔
      (∀ x, yes x → c ≤ (FGLSS.graph (V.constraints x)).indepNum) ∧
      (∀ x, no x → (FGLSS.graph (V.constraints x)).indepNum ≤ s) := by
  apply V.gap_of_optimum
  · intro x w
    rw [← V.score_eq]
    exact FGLSS.score_le_indepNum _ _
  · intro x
    simpa only [V.score_eq] using FGLSS.optimum (V.constraints x)

end DeltaCircuit.Interactive.PCP.Verifier
