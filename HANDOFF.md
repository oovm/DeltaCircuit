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
d935413 Prove normalization of general programs to fully paid programs
3268b71 Generalize program outputs to literals and add wire substitution tools
6a97d7b Prove unpaid gates are literals and restriction cost equality
cab7f34 Add restriction semantics for MOD three gate elimination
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
| `Mod3Restriction.lean` | 带极性字面量的通用直线程序：`paid` 计费、输入限制（`computes_restrictAt`、`cost_restrictAt_eq`）、线替换 `substituteWire`、免费门即字面量（`exists_literal_of_unpaid`）、`eliminateGate`、归一化 `normalize`（任意程序→全计费程序，代价不增、语义不变） |
| `GateCorrectness.lean` | NOT/XOR/AND 扰动与真实翻转一致 |

其他包已有：Query（OR/PARITY 查询 `n` 下界）、Communication（`OneWayEquality.messageCount_lower_bound`）、SpaceTime（流式 equality `width_lower_bound`）、Algebraic（`multiply_perturbation_expansion`）。

## 待办（按优先级）

1. **MOD₃ 完整 `2n−3` 门消除归纳** —— `Mod3GateElimination.lean` 仍是注释桩。
   - 已完成构件（`Mod3Restriction.lean`）：`normalize`（任意程序→全计费程序，代价不增、`Computes` 不变；`Computes` 输出已改为 `Literal`）、`cost_restrictAt_eq`（限制后代价 = 原代价 − `paidReadCount`）、`exists_literal_of_unpaid`（免费门输出恒为字面量且只引用自身输入线）、`substituteWire`/`eliminateGate` 全套语义。
   - 剩余块 C（首门触发引理）：
     * `stateAt a b first second`：在 `a, b` 取三态、其余取假；三态重量 0/1/2 ⇒ `modThree` 两两不同（重量互异模 3，无需选尾部，比 `Mod3.lean` 尾部版本直接）；
     * `wires_agree_of_isolated_first_pair`：首门之外不读 `0,1` 时两组一致赋值在编号 ≥ 2 的线上一致（强归纳 + `GeneralInstruction.evaluate_congr`）；
     * 扇出桥（唯一未写硬点）：需"过滤长度 ≥ 2"从两个不同位置元素推出——先证 `length_filter_ge_two (list) (predicate) (first second : Fin list.length) (first.val < second.val) …`，或把扇出改走 `Finset` 再桥接。
   - 剩余块 D（主归纳）：对 `n` 强归纳；`n ≤ 1` 平凡；`n = 2` 用"零计费程序输出为字面量"（`normalize` 后无指令 ⇒ 输出引用单根输入线，与 MOD₃ 依赖两个输入矛盾）；`n ≥ 3` 先 `normalize`，首门读 `0,1`（全计费且无门线可引），块 C 得 `paidReadCount 0 ≥ 2 ∨ paidReadCount 1 ≥ 2`，对该输入 `restrictAt … false`，`cost_restrictAt_eq` + `computes_restrictAt` + IH 链出 `2n − 3`。
   - 注意：`2n−3` 对 PARITY 在完整二元基下**不成立**（XOR 树只需 `n−1` 门），该界只针对 MOD₃ / 奇数模。文献：Schnorr `Q_{2,3}` 类 `2n−3`；Golovnev 等综述写 `2n−4` 是基例取 0 的弱化版，同一归纳可得。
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
- 本版本无 `List.get_append`/`List.get_append_left`；take/drop/map 拼接的 `.get` 手术直接 `grind` 可解。
- 把长度等式 `rw` 进类型含 `Fin <该长度>` 的假设会报 motive not type correct；改为提供长度不等式让 `omega` 直接推。
- 按结构体模式匹配的 def（如 `substituteWire`）要把被匹配参数放第一位，否则 `simp only [def]` 不归约。
- `refine ⟨by tac, by tac⟩` 逗号解析失败；用 `refine ⟨?_, ?_⟩` 加项目符号。
- 定理陈述里误用 Unicode 减号 `−` 会报 expected token；一律用 ASCII `-`。
