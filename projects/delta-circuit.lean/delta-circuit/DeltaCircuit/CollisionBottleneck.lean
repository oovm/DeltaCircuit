/-
# 撞车瓶颈

DeltaCircuit 的核心引理：如果一条割集是透明的，并且割集上的扰动全为零，
那么割集之外（特别是输出端）的扰动也全为零。

透明门的扰动响应不读取原值，因此割集上的零扰动无法被“重新制造”出来；
混合门是唯一能读取原值、把零扰动重新放大成非零扰动的来源。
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

/-- 撞车瓶颈原理：透明割集上的零扰动不会在输出端复活。 -/
def BottleneckPrinciple (circuit : Circuit Value Delta specification)
    (cut : Finset Nat) : Prop :=
  ∀ assignment : Nat → DualRail Value Delta,
    circuit.DualConsistent assignment →
    DeltaZeroOn specification (fun j => (assignment j).delta) cut →
    ∀ j ∈ circuit.outputs, (assignment j).delta = specification.zeroDelta

end DeltaCircuit
