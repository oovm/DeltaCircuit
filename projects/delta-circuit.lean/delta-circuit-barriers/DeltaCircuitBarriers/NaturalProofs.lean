/-
# 自然证明审计

Razborov–Rudich 自然证明屏障：如果一个不变量同时满足

* 构造性：能在多项式时间内从真值表判定；
* 大范围成立：对随机真值表也大概率成立；

那么只要强伪随机生成器存在，它就不能用来证明电路下界。

DeltaCircuit 的破局方向：审计对象必须读取编译后的内部 `(value, delta)` 结构，
而不是只看整张电路的黑盒输入输出表。
-/
namespace DeltaCircuit.Barriers

/-- 自然性质审计记录。 -/
structure NaturalPropertyAudit where
  /-- 该性质是否可由真值表在多项式时间内判定。 -/
  constructive : Bool
  /-- 该性质是否对随机真值表也大概率成立。 -/
  large : Bool
  deriving DecidableEq, Repr

namespace NaturalPropertyAudit

/-- 是否触发自然证明屏障。 -/
def triggersBarrier (audit : NaturalPropertyAudit) : Bool :=
  audit.constructive && audit.large

end NaturalPropertyAudit

end DeltaCircuit.Barriers
