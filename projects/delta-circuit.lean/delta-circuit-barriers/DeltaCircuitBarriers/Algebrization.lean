/-
# 代数化审计

代数化屏障：只读取低次多项式延拓后的全局次数或线性维数，
通常无法区分 `P` 与 `NP`，因为带代数预言机的模拟构造会给出反例。

DeltaCircuit 的审计方式：检查不变量在低次延拓与预言机模拟下是否保持不变。
-/
namespace DeltaCircuit.Barriers

/-- 代数化审计记录。 -/
structure AlgebrizationAudit where
  /-- 是否使用低次多项式延拓。 -/
  lowDegreeExtension : Bool
  /-- 是否允许代数预言机模拟。 -/
  oracleSimulation : Bool
  deriving DecidableEq, Repr

namespace AlgebrizationAudit

/-- 是否落在代数化屏障的覆盖范围内。 -/
def algebrizes (audit : AlgebrizationAudit) : Bool :=
  audit.lowDegreeExtension && audit.oracleSimulation

end AlgebrizationAudit

end DeltaCircuit.Barriers
