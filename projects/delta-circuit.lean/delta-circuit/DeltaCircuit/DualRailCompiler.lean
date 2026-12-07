/-
# 双线编译

双线编译把源电路中的每根线 `a` 替换成一对线 `(a, da)`：

* 透明门的 `da` 只由输入扰动线性组合得到；
* 混合门的 `da` 可以读取输入原值，因而可能把局部扰动放大。

这里的 `DualCompiled` 是编译后的执行关系，`ValueProjectionSound` 是 Phase 1
需要证明的投影正确性：双线执行的数值投影满足源电路的值语义。
-/
import DeltaCircuit.CircuitDAG

namespace DeltaCircuit

/-- 双线编译的执行关系。输入与输出都按 `(value, delta)` 成对给出。 -/
def DualCompiled (circuit : Circuit Value Delta specification)
    (x : Fin circuit.inputs → Value) (dx : Fin circuit.inputs → Delta)
    (y : Fin circuit.outputs.length → Value) (dy : Fin circuit.outputs.length → Delta) : Prop :=
  ∃ assignment : Nat → DualRail Value Delta,
    (∀ i : Fin circuit.inputs, assignment i.val = ⟨x i, dx i⟩) ∧
    (∀ i : Fin circuit.outputs.length, assignment (circuit.outputs.get i) = ⟨y i, dy i⟩) ∧
    circuit.DualConsistent assignment

/-- 数值投影正确性：任何双线执行结果都投影回源电路的值语义。 -/
def ValueProjectionSound (circuit : Circuit Value Delta specification) : Prop :=
  ∀ (x : Fin circuit.inputs → Value) (dx : Fin circuit.inputs → Delta)
    (y : Fin circuit.outputs.length → Value) (dy : Fin circuit.outputs.length → Delta),
    DualCompiled circuit x dx y dy → circuit.Semantics x y

/-- 双线执行的值投影保持每条门方程。 -/
theorem valueProjectionSound (circuit : Circuit Value Delta specification) :
    ValueProjectionSound circuit := by
  intro x dx y dy compiled
  obtain ⟨assignment, inputAgreement, outputAgreement, consistent⟩ := compiled
  let valueAssignment : Nat → Value := fun wire => (assignment wire).value
  refine ⟨valueAssignment, ?_, ?_, ?_⟩
  · intro i
    have agreement := congrArg DualRail.value (inputAgreement i)
    exact agreement
  · intro i
    have agreement := congrArg DualRail.value (outputAgreement i)
    exact agreement
  · intro i
    have agreement := congrArg DualRail.value (consistent i)
    exact agreement

/-- 对单根输入线施加扰动 `t` 时，双线输入向量。 -/
def singleRailPerturbation (x t : Value) : DualRail Value Value :=
  ⟨x, t⟩

end DeltaCircuit
