/-
安检模块：三大屏障的形式化自检。

任何试图逼近 `P ≠ NP` 或 `TC⁰ ≠ NP` 的新不变量，都应该先通过：

* `Relativization`：把混合门换成黑盒预言机后是否仍然成立；
* `NaturalProofs`：不变量是否同时具备构造性与大范围成立性；
* `Algebrization`：低次代数延拓后是否仍然成立。
-/
import DeltaCircuitBarriers.Relativization
import DeltaCircuitBarriers.NaturalProofs
import DeltaCircuitBarriers.Algebrization
