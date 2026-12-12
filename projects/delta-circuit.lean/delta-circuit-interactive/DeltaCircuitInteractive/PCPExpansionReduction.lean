import DeltaCircuitInteractive.PCPExpansionCut

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud

open Finset

variable {V R : Type} {d q : ℕ} [Fintype R] {E : Instance V R q}

variable [Fintype V] [NeZero q]

/-- Choose the local permutations before quantifying over labelings
or gap thresholds. The existence proof does not give a running time. -/
theorem regularize (E : Instance V R q) :
    ∃ G : Regular (Port R) 9 q, (Sat G.graph ↔ Sat E) ∧
      (∀ f, ∃ g, violated E g ≤ 16 * violated G.graph f) ∧
      ∀ a b, Far E a b → Far G.graph a (b * 288) := by
  classical
  choose p hp using fun v => Expansion.exists_cut (Fiber E v)
  have exp := wire_expands (E := E) p hp
  exact ⟨split (wire E p), split_iff exp (by decide), decode exp (by decide),
    fun _ _ far => split_far exp (by decide) far⟩

theorem regularize_size (R : Type) [Fintype R] :
    Fintype.card (Port R) = 2 * Fintype.card R ∧
      Fintype.card (Port R × Fin 9) = 18 * Fintype.card R := by
  simp only [Port, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  constructor <;> ring

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud
