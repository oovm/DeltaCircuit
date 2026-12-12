import DeltaCircuitInteractive.PCPQuadraticLift
import DeltaCircuitInteractive.PCPCircuitSAT

namespace DeltaCircuit.Interactive.PCP.CircuitSAT.Problem

open Hadamard BLR

variable {σ : GateSpecification Bool Bool} {m : ℕ} (C : Problem σ m)

def gateWire (i : Fin C.dag.nodes.length) : Fin C.dag.wireCount :=
  ⟨C.dag.inputs + i.val, Nat.add_lt_add_left i.isLt _⟩

/-- Pad absent arguments with the output wire. The gate only evaluates
its actual positions; this also covers a constant with no input wires. -/
def source (i : Fin C.dag.nodes.length) (k : ℕ) : Fin C.dag.wireCount :=
  if h : k < (C.dag.nodes.get i).sources.length then
    ⟨(C.dag.nodes.get i).sources.get ⟨k,h⟩,
      (C.dag.wellFormed i _ (List.get_mem ..)).trans (C.gateWire i).isLt⟩
  else C.gateWire i

def gateCell (i : Fin C.dag.nodes.length) : Cell C.dag.wireCount where
  out := C.gateWire i
  a := C.source i 0
  b := C.source i 1
  op x y := (C.dag.nodes.get i).gate.evaluate fun k => if k.val = 0 then x else y

def restrictWires (w : ℕ → Bool) : Cube C.dag.wireCount := fun j => w j.val

theorem gateCell_iff (i : Fin C.dag.nodes.length) (w : ℕ → Bool) :
    (C.gateCell i).Holds (C.restrictWires w) ↔
      w (C.dag.inputs + i.val) = (C.dag.nodes.get i).evaluate w := by
  have args : (fun k : Fin (C.dag.nodes.get i).gate.arity =>
      if k.val = 0 then w (C.source i 0).val else w (C.source i 1).val) =
      (fun k => w ((C.dag.nodes.get i).sources.get
        (Fin.cast (C.dag.nodes.get i).sources_length.symm k))) := by
    funext k
    have hk : k.val < (C.dag.nodes.get i).sources.length := by
      rw [(C.dag.nodes.get i).sources_length]
      exact k.isLt
    have two := hk.trans_le (C.fanin i)
    have sel : (if k.val = 0 then w (C.source i 0).val else w (C.source i 1).val) =
        w (C.source i k.val).val := by
      rcases (show k.val = 0 ∨ k.val = 1 by omega) with h | h <;> simp [h]
    rw [sel, source, dite_eq_left hk]
    rfl
  simp only [Cell.Holds, gateCell, restrictWires, gateWire, Node.evaluate, args]

def outputCell : Cell C.dag.wireCount :=
  let o : Fin C.dag.wireCount := ⟨C.output, C.dag.outputs_valid _ (List.get_mem ..)⟩
  ⟨o, o, o, fun _ _ => true⟩

def cells : Fin (m+1) → Cell C.dag.wireCount :=
  Fin.cases C.outputCell (fun i => C.gateCell (Fin.cast C.size.symm i))

theorem cells_iff (w : ℕ → Bool) :
    (∀ i, (C.cells i).Holds (C.restrictWires w)) ↔
      C.dag.Consistent w ∧ w C.output = true := by
  rw [Fin.forall_fin_succ, and_comm]
  refine and_congr ?_ Iff.rfl
  simp only [cells, Fin.cases_succ, gateCell_iff]
  constructor
  · intro h i
    simpa using h (Fin.cast C.size i)
  · exact fun h i => h _

theorem encoded_sat : (encode C.cells).Sat ↔ C.Sat := by
  rw [encode_iff, C.sat_iff]
  constructor
  · rintro ⟨w, hw⟩
    let ext : ℕ → Bool := fun i => if h : i < C.dag.wireCount then w ⟨i,h⟩ else false
    have eq : C.restrictWires ext = w := by
      funext i
      simp [restrictWires, ext, i.isLt]
    exact ⟨ext, (C.cells_iff ext).mp (eq.symm ▸ hw)⟩
  · rintro ⟨w, hw⟩
    exact ⟨_, (C.cells_iff w).mpr hw⟩

end DeltaCircuit.Interactive.PCP.CircuitSAT.Problem
