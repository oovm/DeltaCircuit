import DeltaCircuitInteractive.PCPCircuitInstance

namespace DeltaCircuit.Interactive.PCP.CircuitSAT.Problem

open Hadamard Hadamard.Alphabet BLR Finset

variable {σ : GateSpecification Bool Bool} {m : ℕ} (C : Problem σ m)

/-- Use one real execution on all wires. Only the output test changes
its first answer: the other two padded copies still report the wire. -/
def candidate (w : Cube C.dag.wireCount) : C.Site → Fin 8 :=
  Sum.elim (fun i => View.code 3 (fun _ => w i))
    (fun r => View.code 3 (fun j =>
      if r = 0 ∧ j = 0 then true else w ((C.cells r).view.addr j)))

private theorem candidate_pass (w : ℕ → Bool) (gates : C.dag.Consistent w)
    (i : Fin m) (j : Fin 3) :
    (C.initial (i.succ,j)).passes (C.candidate (C.restrictWires w)) = true := by
  have ok := (Cell.view_iff C.cells (C.restrictWires w) i.succ).mpr (by
    rw [cells, Fin.cases_succ, gateCell_iff]
    exact gates _)
  unfold View.accepts at ok
  simp only [initial, View.incidence, Edge.passes, candidate, Sum.elim_inl, Sum.elim_inr,
    Equiv.symm_apply_apply, Fin.succ_ne_zero, false_and, ite_false, ok, beq_self_eq_true,
    Bool.and_true]

private theorem candidate_output (w : ℕ → Bool) (miss : w C.output = false) (j : Fin 3) :
    (C.initial (0,j)).passes (C.candidate (C.restrictWires w)) = !decide (j = 0) := by
  simp only [initial, View.incidence, Edge.passes, candidate, Sum.elim_inl, Sum.elim_inr,
    Equiv.symm_apply_apply, cells, Fin.cases_zero]
  by_cases h : j = 0
  · subst j
    simp [Cell.view, outputCell, restrictWires, miss]
  · simp [Cell.view, outputCell, h]

theorem initial_exact (bad : ¬ C.Sat) :
    (∀ label, 1 ≤ violated C.initial label) ∧ ∃ label, violated C.initial label = 1 := by
  constructor
  · intro label
    exact Nat.pos_of_ne_zero fun h =>
      bad (C.initial_iff.mp ⟨label, (violated_zero_iff _ _).mp h⟩)
  obtain ⟨y, dy, run⟩ := C.dag.exists_dualCompiled (fun _ => false) (fun _ => σ.zeroDelta)
  obtain ⟨w, _, _, gates⟩ := valueProjectionSound C.dag _ _ y dy run
  have miss : w C.output = false :=
    Bool.eq_false_iff.mpr fun hit => bad (C.sat_iff.mpr ⟨w, gates, hit⟩)
  refine ⟨C.candidate (C.restrictWires w), ?_⟩
  rw [violated, weight_pair, Fin.sum_univ_succ]
  simp [C.candidate_pass w gates, C.candidate_output w miss, weight, bit]

end DeltaCircuit.Interactive.PCP.CircuitSAT.Problem
