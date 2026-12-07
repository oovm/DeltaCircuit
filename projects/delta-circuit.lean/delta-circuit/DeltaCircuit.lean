/-
DeltaCircuit 基库公共入口。

四个核心模块分别承担：

* `DeltaCircuit.Perturbation`：值域/扰动域接口与语义等价；
* `DeltaCircuit.CircuitDAG`：通用 DAG、扇出、割集与双线一致性；
* `DeltaCircuit.DualRailCompiler`：`a ↦ (a, da)` 的双线编译关系；
* `DeltaCircuit.CollisionBottleneck`：透明割集上的扰动零传播与瓶颈原理。
-/
import DeltaCircuit.Perturbation
import DeltaCircuit.CircuitDAG
import DeltaCircuit.DualRailCompiler
import DeltaCircuit.CollisionBottleneck
