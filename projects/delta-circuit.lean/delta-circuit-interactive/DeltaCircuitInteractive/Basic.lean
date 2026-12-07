/-
# 随机、猜值与交互

交互方向在布尔电路上增加两类线：

* 猜值线 `w`：编译成 `(w, dw)`，其中 `dw` 是自由的；
* 随机线 `r`：编译成 `(r, dr = 0)`，即两侧共享同一随机种子。

`dr = 0` 的耦合把随机电路退化成一族确定性 DeltaCircuit；
`dw` 的自由度则对应 NP 证据可以随输入扰动一起更换。
-/
import DeltaCircuit.CircuitDAG
import DeltaCircuitQueryComplexity.Basic

namespace DeltaCircuit.Interactive

open DeltaCircuit

/-- 猜值模式。 -/
inductive WitnessMode where
  /-- 确定性输入：扰动唯一确定。 -/
  | deterministic
  /-- 存在量词下的自由猜值：`dw` 可以任意选择。 -/
  | guessed
  deriving DecidableEq, Repr

/-- 随机源耦合模式。 -/
inductive RandomnessMode where
  /-- 两侧共享同一随机种子，`dr = 0`。 -/
  | coupled
  /-- 两侧允许独立随机源。 -/
  | independent
  deriving DecidableEq, Repr

/-- 交互式输入：确定性输入、证据与随机种子。 -/
structure InteractiveInput (inputCount witnessCount randomCount : Nat) where
  input : Fin inputCount → Bool
  witness : Fin witnessCount → Bool
  randomness : Fin randomCount → Bool

end DeltaCircuit.Interactive
