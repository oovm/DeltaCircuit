/-
# Baker–Gill–Solovay 相对化分离

Phase 1 目标：形式化 `P^A ≠ NP^A` 的预言机构造。

DeltaCircuit 视角：

* 把混合门替换成预言机 `O` 后，任何只数门数的下界论证都会被黑盒洗牌；
* 用逐步对角化构造 `A`，使 `P^A` 与 `NP^A` 分离；
* 该构造同时给出 `DeltaCircuitBarriers.Relativization` 的审计样例。

本文件目前只固定问题入口，具体陈述与证明在 Phase 1 中补齐。
-/
