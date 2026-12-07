/-
# Morgenstern 有界系数 FFT 下界

Phase 1 目标：用五条 DeltaCircuit 引理重证 Morgenstern 的

`(1/2) N log₂ N`

有界系数 FFT 下界。

证明骨架：

1. 把每个蝴蝶变换编译成透明门；
2. 用有界系数条件控制每层扰动范数；
3. 在输出端用范数增长给出层数下界。

本文件目前只固定问题入口，具体陈述与证明在 Phase 1 中补齐。
-/
