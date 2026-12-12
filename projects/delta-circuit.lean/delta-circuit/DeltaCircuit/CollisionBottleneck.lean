/-
# 撞车瓶颈

DeltaCircuit 的核心引理：如果一个区域只含透明门，并且区域边界上的扰动全为零，
那么区域内所有门输出的扰动也保持为零。

证明直接使用拓扑序：第 `i` 个门的源线要么是原始输入，要么来自更早的门。
若所有源扰动均为零，透明门的 `deltaEvaluate_zero` 就给出零输出。
本引理仅使用透明门接口中的保零律；混合门若给出精确差分，也可以另证保零。
-/
import DeltaCircuit.CircuitDAG

namespace DeltaCircuit

namespace TransparentGate

variable {Value Delta : Type*} {specification : GateSpecification Value Delta} {arity : Nat}

/-- 全零输入扰动经过透明门后仍然为零。 -/
theorem deltaEvaluate_of_zero (gate : TransparentGate Value Delta specification arity)
    (deltas : Fin arity → Delta)
    (h : ∀ k, deltas k = specification.zeroDelta) :
    gate.deltaEvaluate deltas = specification.zeroDelta := by
  have hd : deltas = fun _ => specification.zeroDelta := funext h
  simpa [hd] using gate.deltaEvaluate_zero

/-- 透明门对逐点扰动加法保持线性。 -/
theorem deltaEvaluate_additive (gate : TransparentGate Value Delta specification arity)
    (d₁ d₂ : Fin arity → Delta) :
    gate.deltaEvaluate (fun k => specification.addDelta (d₁ k) (d₂ k)) =
      specification.addDelta (gate.deltaEvaluate d₁) (gate.deltaEvaluate d₂) :=
  gate.deltaEvaluate_add d₁ d₂

end TransparentGate

namespace Circuit

variable {Value Delta : Type*} {specification : GateSpecification Value Delta}

/-- 第 `i` 个门的输出线编号。 -/
def outputWire (circuit : Circuit Value Delta specification) (i : Nat) : Nat :=
  circuit.inputs + i

/-- 截至第 `bound` 个门（不含）的所有输出线。 -/
def prefixWires (circuit : Circuit Value Delta specification) (bound : Nat) : Set Nat :=
  {wire | ∃ i, i < bound ∧ wire = circuit.outputWire i}

/--
透明屏障：`guarded` 是一组门索引，要求其中每个门透明。
`boundary` 是一组已经保证零扰动的线；`closed` 要求每个受保护门的源线
要么在 `boundary` 中，要么是更早的受保护门输出。
-/
structure TransparentBarrier (circuit : Circuit Value Delta specification) where
  guarded : Finset Nat
  boundary : Finset Nat
  guarded_valid : ∀ i, i ∈ guarded → i < circuit.nodes.length
  transparent : ∀ i, (membership : i ∈ guarded) →
    (circuit.nodes.get ⟨i, guarded_valid i membership⟩).IsTransparent
  sources_closed : ∀ i, (membership : i ∈ guarded) →
    ∀ source ∈ (circuit.nodes.get ⟨i, guarded_valid i membership⟩).sources,
      source ∈ boundary ∨ ∃ j ∈ guarded, j < i ∧ source = circuit.outputWire j

/-- 若门的所有源线扰动为零且门透明，则输出扰动为零。 -/
theorem deltaEvaluate_eq_zero_of_sources_zero
    (circuit : Circuit Value Delta specification)
    (assignment : Nat → DualRail Value Delta)
    (consistent : circuit.DualConsistent assignment)
    (i : Fin circuit.nodes.length)
    (transparent : (circuit.nodes.get i).IsTransparent)
    (sourcesZero : ∀ source ∈ (circuit.nodes.get i).sources,
      (assignment source).delta = specification.zeroDelta) :
    (assignment (circuit.outputWire i.val)).delta = specification.zeroDelta := by
  cases nodeCase : circuit.nodes.get i with
  | mk gate sources sourcesLength =>
      cases gate with
      | transparent arity transparentGate =>
          have consistency := consistent i
          rw [nodeCase] at consistency
          have valueEquality :
              assignment (circuit.inputs + i.val) =
                { value := (Node.mk (Gate.transparent arity transparentGate) sources
                    sourcesLength).evaluate fun j => (assignment j).value
                  delta := (Node.mk (Gate.transparent arity transparentGate) sources
                    sourcesLength).deltaEvaluate
                      (fun j => (assignment j).value) (fun j => (assignment j).delta) } := by
            simpa only [outputWire] using consistency
          have deltaEquality := congrArg DualRail.delta valueEquality
          simp only [outputWire]
          rw [deltaEquality]
          have zeroForGate : ∀ k : Fin arity,
              (assignment (sources.get (Fin.cast sourcesLength.symm k))).delta =
                specification.zeroDelta := by
            intro k
            apply sourcesZero
            rw [nodeCase]
            exact List.get_mem _ _
          exact transparentGate.deltaEvaluate_of_zero _ zeroForGate
      | mixing arity mixingGate =>
          have nodeTransparent :
              (Node.mk (Gate.mixing arity mixingGate) sources sourcesLength).IsTransparent := by
            rw [← nodeCase]
            exact transparent
          simp [Node.IsTransparent, Gate.IsTransparent] at nodeTransparent

/--
透明屏障传播定理：边界零扰动时，所有受保护门输出零扰动。
对门索引做强归纳；闭合条件保证每个内部源线来自更小的受保护索引。
-/
theorem TransparentBarrier.guarded_delta_zero
    (circuit : Circuit Value Delta specification)
    (barrier : circuit.TransparentBarrier)
    (assignment : Nat → DualRail Value Delta)
    (consistent : circuit.DualConsistent assignment)
    (boundaryZero : DeltaZeroOn specification (fun j => (assignment j).delta) barrier.boundary) :
    ∀ i ∈ barrier.guarded,
      (assignment (circuit.outputWire i)).delta = specification.zeroDelta := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i inductionHypothesis =>
      intro guardedMembership
      have valid := barrier.guarded_valid i guardedMembership
      let index : Fin circuit.nodes.length := ⟨i, valid⟩
      have transparent := barrier.transparent i guardedMembership
      apply circuit.deltaEvaluate_eq_zero_of_sources_zero assignment consistent index transparent
      intro source sourceMember
      rcases barrier.sources_closed i guardedMembership source sourceMember with
        inBoundary | ⟨j, jGuarded, jLess, sourceEquality⟩
      · exact boundaryZero source inBoundary
      · rw [sourceEquality]
        exact inductionHypothesis j jLess jGuarded

/-- 撞车瓶颈原理：若所有输出线位于边界或受保护区域，则输出扰动为零。 -/
theorem TransparentBarrier.outputs_delta_zero
    (circuit : Circuit Value Delta specification)
    (barrier : circuit.TransparentBarrier)
    (assignment : Nat → DualRail Value Delta)
    (consistent : circuit.DualConsistent assignment)
    (boundaryZero : DeltaZeroOn specification (fun j => (assignment j).delta) barrier.boundary)
    (outputsCovered : ∀ output ∈ circuit.outputs,
      output ∈ barrier.boundary ∨
        ∃ i ∈ barrier.guarded, output = circuit.outputWire i) :
    ∀ output ∈ circuit.outputs,
      (assignment output).delta = specification.zeroDelta := by
  intro output outputMember
  rcases outputsCovered output outputMember with
    inBoundary | ⟨i, iGuarded, outputEquality⟩
  · exact boundaryZero output inBoundary
  · rw [outputEquality]
    exact barrier.guarded_delta_zero circuit assignment consistent boundaryZero i iGuarded

end Circuit

end DeltaCircuit
