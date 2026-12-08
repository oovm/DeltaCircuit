# DeltaCircuit 交接文档

## 环境与仓库

- 仓库：`E:\vmz 全栈开发\DeltaCircuit`，分支 `dev`，**尚未推送**。
- Lean `v4.36.0` + Mathlib `v4.36.0`，Windows PowerShell。
- Lean 工程在 `projects/delta-circuit.lean/` 下，**每个子包是独立 lake 工程**，没有顶层 lakefile。
- 构建必须在子包目录内执行，例如：

```powershell
cd "E:\vmz 全栈开发\DeltaCircuit\projects\delta-circuit.lean\delta-circuit-boolean-complexity"
lake build DeltaCircuitBooleanComplexity
```

（在 `projects/delta-circuit.lean` 根目录直接 `lake build` 会报 “no configuration file”。）

## 最新提交

```
dabfb6a Prove parity certificate length lower bound
3ffdf31 Prove exponential CNF lower bound for parity
a6ba139 Prove MOD three first gate input has fanout at least two
cc402b7 Prove exponential DNF lower bound for parity
```

工作区仅剩与本次工作无关的 `projects/kirchhoff/*` 删除（历史遗留，**不要提交**）。各包构建只有 Mathlib module 系统警告，无 `sorry`。

## 已完成内容（布尔包）

路径：`projects/delta-circuit.lean/delta-circuit-boolean-complexity/DeltaCircuitBooleanComplexity/`

| 文件 | 内容 |
| --- | --- |
| `Perturbation.lean`（底座包） | `GateSpecification`、`DualRail`、`RespectsEquivalence` |
| `CircuitDAG.lean`（底座包） | `Gate`、`Node`、`Circuit`、`Consistent`、`TransparentCut`、`DeltaZeroOn` |
| `DualRailCompiler.lean`（底座包） | `DualCompiled`、`valueProjectionSound` |
| `CollisionBottleneck.lean`（底座包） | `TransparentBarrier`、`guarded_delta_zero`、`outputs_delta_zero` |
| `Basic.lean` | `booleanSpecification`、NOT/XOR/AND 门、`BinaryBooleanOperation` |
| `Parity.lean` | `flipInput`、`parity`、`parity_flip`、`parity_dependsOn` |
| `Formula.lean` | `Formula` 深度光锥界 `parity_depth_bound` |
| `LightCone.lean` | 分层电路 `n ≤ 2^d` 界 |
| `Restriction.lean` | `PrefixRestriction`、`parity_extend_flip` |
| `SortingLowerBound.lean` | 比较树 `n! ≤ 2^d` |
| `DnfParityLowerBound.lean` | `dnf_length_lower_bound`（`2^n` 项） |
| `CnfParityLowerBound.lean` | `cnf_length_lower_bound`（`2^n` 子句） |
| `ParityCertificate.lean` | `parity_certificate_length_lower_bound`（证书长度 ≥ n） |
| `Mod3.lean` | 三态碰撞、`modThree_no_single_bit_factorization`、`modThree_pairValues_fixed`、`shiftedResidue` |
| `BooleanProgram.lean` | 直线程序语义、扇出 `fanout`、`all_gate_outputs_equal_of_first_collision`、`modThree_not_computed_with_isolated_first_gate`、`first_gate_input_fanout_at_least_two` |
| `Mod3Restriction.lean` | 带极性字面量的通用直线程序、`paid` 计费、输入限制的语义（`evaluate_restrictAssignment`、`consistent_restrictAt`、`computes_restrictAt`）与代价不增（`cost_restrictAt_le`） |
| `GateCorrectness.lean` | NOT/XOR/AND 扰动与真实翻转一致 |

其他包已有：Query（OR/PARITY 查询 `n` 下界）、Communication（`OneWayEquality.messageCount_lower_bound`）、SpaceTime（流式 equality `width_lower_bound`）、Algebraic（`multiply_perturbation_expansion`）。

## 待办（按优先级）

1. **MOD₃ 完整 `2n−3` 门消除归纳** —— `Mod3GateElimination.lean` 目前只是注释桩。
   - 已完成：`Mod3Restriction.lean` 的带极性字面量程序与 `paid` 计费；固定一个输入为 `false` 后仍是同一 MOD₃ 判定（`computes_restrictAt`），代价不增（`cost_restrictAt_le`）。
   - 剩余步骤：(a) 受限程序代价下降恰为读取被固定输入的计费门数；(b) 归一化：自由门（单输入/常量）输出必为某个字面量，可内联，得到全 `paid` 程序且代价不增；(c) 首门触发引理：首门读两个不同输入，若两者扇出都为 1 则整个电路只经首门一个比特依赖它们，与三态碰撞矛盾；(d) 对归一化程序归纳，每步删去至少两门。
   - 计划：对输入数 `n` 归纳；选扇出 `d ≥ 2` 的变量固定为 `false`（不改变重量，余数不平移），删掉读取它的 `d` 个计费门，得 `g − d ≥ 2(n−1) − 3`，故 `g ≥ 2n − 3`；基例 `n = 2` 需要一门：三种剩余类的函数分别是 NOR、XOR、AND，都不是字面量。
   - 卡点：若所有变量扇出 ≤ 1，删门只减 1，归纳只给 `2n−4`。归一化后首门必读两个不同输入，用“首门隔离 + 三态碰撞”排除（`first_gate_input_fanout_at_least_two` 已做首门读 `0,1` 的特例），因此触发引理是补齐 `2n−3` 的关键。**先核对蓝图中该定理的精确陈述再动手。**
   - 注意：`2n−3` 对 PARITY 在完整二元基下**不成立**（XOR 树只需 `n−1` 门），该界只针对 MOD₃ / 奇数模；不要误把 PARITY 同名定理写出来。文献中 Schnorr 的 `Q_{2,3}` 类给出 `2n−3`，而 Golovnev 等人的综述只写 `2n−4`（基例取 0 的弱化版本），两版都能由同一归纳得到。
2. AC⁰ 随机限制 / Switching Lemma（`ParityAC0.lean` 仍是桩）。
3. `SortingCollision.lean` 仍是桩（实际比较树下界已在 `SortingLowerBound.lean`）。

## 规范与坑

- 禁止 `sorry`/`admit`/`axiom`；注释中文、标识符英文；公开名避免缩写。
- 按逻辑块提交，commit message 全英文、不含冒号；当前未推送。
- `partial` 是 Lean 保留字，变量名不能用。
- Lean 4.36 无 `Bool.true_ne_false`（只有 `Bool.false_ne_true`）；需要时用 `Bool.false_ne_true h.symm`。
- `unfold ... at h ⊢` 在目标已被 `intro` 展开后会失败，只展开所需假设。
- 本环境支持 `push Not at h`（新的 `push_neg` 写法）。
- 证明里 `List.mem_toFinset` / `List.mem_map` 需显式给出构造，不要对并集目标用匿名构造子。
