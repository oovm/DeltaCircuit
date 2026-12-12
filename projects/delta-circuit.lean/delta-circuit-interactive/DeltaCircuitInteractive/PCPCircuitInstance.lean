import DeltaCircuitInteractive.PCPConstraintGap
import DeltaCircuitInteractive.PCPCircuitCells

namespace DeltaCircuit.Interactive.PCP

open Hadamard Hadamard.Alphabet BLR

namespace Hadamard.Cell

variable {n : ℕ}

def view (c : Cell n) : View (Fin n) 3 where
  addr := ![c.out, c.a, c.b]
  check v := v 0 == c.op (v 1) (v 2)

theorem view_iff {R : Type} (F : R → Cell n) (w : Cube n) (r : R) :
    View.accepts (fun i => (F i).view) w r = true ↔ (F r).Holds w := by
  change (w (F r).out == (F r).op (w (F r).a) (w (F r).b)) = true ↔ _
  exact beq_iff_eq

end Hadamard.Cell

namespace CircuitSAT.Problem

variable {σ : GateSpecification Bool Bool} {m : ℕ} (C : Problem σ m)

abbrev Site := Fin C.dag.wireCount ⊕ Fin (m+1)
abbrev Check (m : ℕ) := Fin (m+1) × Fin 3

/-- One vertex per wire and one per equation, including the output check.
Padding a short gate repeats its output address, never a fresh variable. -/
def initial : Instance C.Site (Check m) 8 :=
  View.incidence (fun i => (C.cells i).view)

theorem initial_iff : Alphabet.Sat C.initial ↔ C.Sat := by
  rw [initial, View.incidence_iff, ← C.encoded_sat, encode_iff]
  simp only [Cell.view_iff]

theorem initial_size :
    Fintype.card C.Site = C.dag.wireCount + (m+1) ∧ Fintype.card (Check m) = (m+1)*3 := by
  simp only [Site, Check, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, and_self]

theorem initial_far (bad : ¬ C.Sat) : Far C.initial 1 ((m+1)*3) := by
  rw [← C.initial_size.2]
  exact far_of_unsat C.initial (fun h => bad (C.initial_iff.mp h))

end CircuitSAT.Problem

end DeltaCircuit.Interactive.PCP
