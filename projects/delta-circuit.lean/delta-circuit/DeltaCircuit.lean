/-
DeltaCircuit 基库公共入口。

核心模块分别承担：

* `DeltaCircuit.Perturbation`：值域/扰动域接口与语义等价；
* `DeltaCircuit.CircuitDAG`：通用 DAG、扇出、割集与双线一致性；
* `DeltaCircuit.DualRailCompiler`：`a ↦ (a, da)` 的双线编译关系；
* `DeltaCircuit.CollisionBottleneck`：透明割集上的扰动零传播与瓶颈原理。
* `DeltaCircuit.ExactResponse`：双轨执行存在性与两次真实运行的相容性。
* `DeltaCircuit.Distinguishability`：模拟预序的单调见证与精确有限接口容量。
* `DeltaCircuit.ContextCost`：共同上下文中的替换代价与可达性。
* `DeltaCircuit.JointResponse`：共同观测下的线性隔离与逐项消去。
-/
import DeltaCircuit.Perturbation
import DeltaCircuit.CircuitDAG
import DeltaCircuit.WireDepth
import DeltaCircuit.DualRailCompiler
import DeltaCircuit.CollisionBottleneck
import DeltaCircuit.ExactResponse
import DeltaCircuit.Distinguishability
import DeltaCircuit.ObservableCut
import DeltaCircuit.TransparentResponse
import DeltaCircuit.ResponseCapacity
import DeltaCircuit.BudgetWitness
import DeltaCircuit.FiniteTests
import DeltaCircuit.FiniteTestLimits
import DeltaCircuit.ContextCost
import DeltaCircuit.JointResponse
import DeltaCircuit.JointSamples
import DeltaCircuit.ResidualSamples
import DeltaCircuit.OperatorSamples
import DeltaCircuit.OperatorPool
import DeltaCircuit.AdaptiveProbe
