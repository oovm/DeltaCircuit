/-
# 预言机门

预言机 `O : Bool → Bool` 有两种编译方式：

1. 扰动程序输入 `x ↦ x ⊕ t`，黑盒不变：
   `ΔO(u) = O(u ⊕ du) ⊕ O(u)`；
2. 输入不动，直接扰动黑盒真值表：
   `ΔO(u) = O'(u) ⊕ O(u)`，其中 `O'` 与 `O` 只在一个地址上不同。

两者都是混合门：黑盒可以把一个局部地址扰动直接送到任意真值表条目。
-/
import DeltaCircuit.CircuitDAG
import DeltaCircuit.DualRailCompiler
import DeltaCircuitBooleanComplexity.Basic

namespace DeltaCircuit.QueryComplexity

open DeltaCircuit
open DeltaCircuit.BooleanComplexity

/-- 预言机调用门：混合门，扰动响应为 `O(u ⊕ du) ⊕ O(u)`。 -/
def oracleGate (oracle : Bool → Bool) : Gate Bool Bool booleanSpecification :=
  .mixing 1
    { evaluate := fun values => oracle (values 0)
      deltaEvaluate := fun values deltas =>
        oracle (values 0 != deltas 0) != oracle (values 0) }

/-- 在单个地址上翻转黑盒真值表。 -/
def flipOracle (oracle : Bool → Bool) (address : Bool) : Bool → Bool :=
  fun query => if query = address then !(oracle query) else oracle query

theorem oracleGate_not_transparent (oracle : Bool → Bool) :
    ¬ (oracleGate oracle).IsTransparent := by
  simp [oracleGate, Gate.IsTransparent]

end DeltaCircuit.QueryComplexity
