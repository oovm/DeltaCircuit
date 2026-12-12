import DeltaCircuitInteractive.PCPWireTest

namespace DeltaCircuit.Interactive.PCP.CircuitSAT

/-- Select an output of an existing binary-fan-in DAG. Inputs remain
existential; the table records input wires and all shared gate outputs. -/
structure Problem (σ : GateSpecification Bool Bool) (m : ℕ) where
  dag : Circuit Bool Bool σ
  size : dag.nodes.length = m
  out : Fin dag.outputs.length
  fanin : ∀ i : Fin dag.nodes.length, (dag.nodes.get i).sources.length ≤ 2

namespace Problem

variable {σ : GateSpecification Bool Bool} {m : ℕ} (C : Problem σ m)

def output : ℕ := C.dag.outputs.get C.out

def Sat : Prop := ∃ x y, C.dag.Semantics x y ∧ y C.out = true

theorem sat_iff : C.Sat ↔ ∃ w, C.dag.Consistent w ∧ w C.output = true := by
  constructor
  · rintro ⟨x, y, ⟨w, _, outs, gates⟩, hit⟩
    exact ⟨w, gates, (outs C.out).trans hit⟩
  · rintro ⟨w, gates, hit⟩
    exact ⟨fun i => w i.val, fun i => w (C.dag.outputs.get i),
      ⟨w, fun _ => rfl, fun _ => rfl, gates⟩, hit⟩

def equation (i : Fin m) : Test :=
  let j := Fin.cast C.size.symm i
  gateTest (C.dag.inputs + i.val) (C.dag.nodes.get j) (C.fanin j)

/-- Tape zero checks the selected output; each remaining tape checks one gate. -/
def test : Fin (m+1) → Test := Fin.cases (outputTest C.output) C.equation

def checker (σ : GateSpecification Bool Bool) (m : ℕ) :
    Strategy (Problem σ m) ℕ (Fin (m+1)) 3 := strategy test

theorem check_output (w : ℕ → Bool) :
    (checker σ m).verifier.accept C 0 w = w C.output := by
  rw [checker, strategy_accept]
  rfl

theorem check_gate (i : Fin m) (w : ℕ → Bool) :
    (checker σ m).verifier.accept C i.succ w = true ↔
      w (C.dag.inputs + i.val) = (C.dag.nodes.get (Fin.cast C.size.symm i)).evaluate w := by
  rw [checker, strategy_accept]
  simp only [test, Fin.cases_succ, equation, gateTest_iff]

theorem all_gates (w : ℕ → Bool) :
    (∀ i : Fin m, (checker σ m).verifier.accept C i.succ w = true) ↔ C.dag.Consistent w := by
  constructor
  · intro pass j
    simpa using (C.check_gate (Fin.cast C.size j) w).mp (pass _)
  · intro gates i
    exact (C.check_gate i w).mpr (gates (Fin.cast C.size.symm i))

theorem perfect_iff (w : ℕ → Bool) :
    (∀ r, (checker σ m).verifier.accept C r w = true) ↔
      C.dag.Consistent w ∧ w C.output = true := by
  rw [Fin.forall_fin_succ, check_output, all_gates, and_comm]

theorem sat_iff_perfect :
    C.Sat ↔ ∃ w, ∀ r, (checker σ m).verifier.accept C r w = true := by
  simp only [perfect_iff, sat_iff]

end Problem

end DeltaCircuit.Interactive.PCP.CircuitSAT
