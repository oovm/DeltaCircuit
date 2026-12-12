# DeltaCircuit

## 差分电路与扰动复杂度

DeltaCircuit 研究输入改变时，计算过程中哪些信息必须保留下来。项目用一对运行定义差分，再把目标函数需要区分的输入与计算模型能区分的输入相比较，由此证明门数、通信量和流式状态的下界。

## 从哪里读起

[《差分电路与扰动复杂度》](documentation/README.md)从一棵比较树开始，逐步讨论门数、通信、查询和证明验证。想先看一次完整的下界证明，可以读[混合门容量与布尔内积](documentation/chapters/06-混合门容量与布尔内积.md)。

若关心为什么抽查少数几位就能检验证明，从[一张只有三根线的证明表](documentation/chapters/09-证明表的差分与局部检验.md)读起，再看[PCP 定理怎样限制近似算法](documentation/chapters/10-PCP定理与不可近似性.md)。

从[导读](documentation/科普-从渐进谱到-depth-到差分电路.md)可以读到同一内积问题的两份证明。[附录](documentation/chapters/附录-证明与文献.md)集中列出正文命题对应的形式证明和参考文献。
