/-
# PARITY 不属于 AC⁰

Phase 1 目标：用随机限制与敏感度坍缩形式化 `PARITY ∉ AC⁰`。

DeltaCircuit 视角：

* XOR 是透明门，PARITY 是纯透明电路；
* AND/OR 是混合门，深度受限时每次随机限制会消灭大量混合门；
* 限制后的电路退化为透明电路，无法区分 PARITY 的两个分支。

本文件目前只固定问题入口，具体陈述与证明在 Phase 1 中补齐。
-/
