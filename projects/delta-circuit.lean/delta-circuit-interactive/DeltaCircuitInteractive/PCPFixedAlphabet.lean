import DeltaCircuitInteractive.PCPNineView

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet

abbrev Vertex (V R : Type) (q : ℕ) := Address V R q ⊕ Tapes R q
abbrev Link (R : Type) (q : ℕ) := Tapes R q × Fin 9

variable {V R : Type} {q : ℕ} (E : Instance V R q)

/-- One label represents the complete nine-bit answer string, regardless
of the input alphabet. Edge occurrences include repeated queries. -/
def shrink : Instance (Vertex V R q) (Link R q) 512 := View.incidence (views E)

theorem shrink_sat (sat : Sat E) : Sat (shrink E) := by
  obtain ⟨p, ok⟩ := Composition.perfect (blocks E) (fits E sat)
  apply View.satisfied (views E) p
  intro s
  rw [views_accept]
  exact ok s

variable [Fintype R]

theorem shrink_far [NeZero q] {a b : ℕ} (far : Far E a b) :
    Far (shrink E) a (1728*b) := by
  have eq : 1728*b = (192*b)*9 := by ring
  rw [eq]
  apply View.gap (views E)
  intro w
  rw [views_rejected]
  exact reject E far w

theorem vertex_count (V R : Type) [Fintype V] [Fintype R] (q : ℕ) :
    Fintype.card (Vertex V R q) = Fintype.card V * 2^q + Fintype.card R * 2^(q*q) +
      Fintype.card R * 2^(3 + q + 4*(q*q)) := by
  rw [Fintype.card_sum, address_count, tape_count]

theorem link_count (R : Type) [Fintype R] (q : ℕ) :
    Fintype.card (Link R q) = Fintype.card R * 2^(3 + q + 4*(q*q)) * 9 := by
  rw [Fintype.card_prod, tape_count, Fintype.card_fin]

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet
