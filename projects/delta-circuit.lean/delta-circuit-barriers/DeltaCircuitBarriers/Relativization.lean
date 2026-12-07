/-
# 相对化审计

相对化审计把电路中的每个混合门替换成黑盒预言机：

* 如果下界证明只数门数、不读取混合门的内部运算，那么它在预言机世界中也成立；
* 但存在 `P^A = NP^A` 的预言机，因此这类证明无法分离 `P` 与 `NP`。
-/
import DeltaCircuit.CircuitDAG
import DeltaCircuitQueryComplexity.Basic

namespace DeltaCircuit.Barriers

/-- 相对化审计记录：命题在基座世界与预言机世界中的真值。 -/
structure RelativizationAudit where
  /-- 命题在普通电路世界中是否成立。 -/
  baseWorld : Bool
  /-- 命题在把混合门替换成黑盒预言机后是否成立。 -/
  oracleWorld : Bool
  deriving DecidableEq, Repr

namespace RelativizationAudit

/-- 若两个世界都成立，则该论证相对化。 -/
def relativizes (audit : RelativizationAudit) : Bool :=
  audit.baseWorld && audit.oracleWorld

end RelativizationAudit

end DeltaCircuit.Barriers
