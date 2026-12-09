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
| `SortingCollision.lean` | 比较网络交换比特计数 `sorting_network_comparator_lower_bound`（`n! ≤ 2^m`） |
| `Ac0Formula.lean` | 无界扇入 AC⁰ 公式：求值、深度、规模、输入集合、限制化简 `restrictAt` 及求值一致性 |
| `CnfDnfDecisionTree.lean` | DNF 限制 `Dnf.restrictAt`、判定树、规范判定树 `canonicalTree`、正确性与高度上界 |
| `DecisionTreeNormalForm.lean` | 判定树到窄 DNF `toDnf` / 窄 CNF `toCnf` 的转换、求值一致性与宽度界 |
| `SwitchingLemmaSetup.lean` | `RandomRestriction`、限制语义、坏限制 `Dnf.IsBad`、长路径提取 `DecisionTree.findPath` |
| `SwitchingLemmaFreeVars.lean` | `Dnf.AllFree` 不变量、坏限制路径变量都自由且两两不同（`path_variables_free`、`path_variables_nodup`） |
| `SwitchingLemmaCounting.lean` | 限制族基数 `C(n,ℓ)·2^n`、像限制 `RandomRestriction.image` 与自由变量数 |
| `DnfParityLowerBound.lean` | `dnf_length_lower_bound`（`2^n` 项） |
| `CnfParityLowerBound.lean` | `cnf_length_lower_bound`（`2^n` 子句） |
| `ParityCertificate.lean` | `parity_certificate_length_lower_bound`（证书长度 ≥ n） |
| `Mod3.lean` | 三态碰撞、`modThree_no_single_bit_factorization`、`modThree_pairValues_fixed`、`shiftedResidue` |
| `BooleanProgram.lean` | 直线程序语义、扇出 `fanout`、`first_gate_input_fanout_at_least_two` |
| `Mod3Restriction.lean` | 带极性字面量程序、输入限制、线替换、免费门归一化 `normalize` |
| `Mod3GateElimination.lean` | **`modThree_cost_lower_bound`：任意计算 `MOD₃` 的程序代价至少 `2n - 3`** |
| `GateCorrectness.lean` | NOT/XOR/AND 扰动与真实翻转一致 |

其他包已有：Query（OR/PARITY 查询 `n` 下界）、Communication（`OneWayEquality.messageCount_lower_bound`、
`FoolingSet.foolingSet_card_le_pow_depth`、`equality_depth_lower_bound`：确定性两方协议与愚弄集撞车下界、
`RankBottleneck.targetMatrix_rank_le_leaves_card`、`equality_depth_lower_bound_via_rank`：通信矩阵秩瓶颈）、
SpaceTime（流式 equality `width_lower_bound`、回文串 `StreamingPalindrome.width_lower_bound`）、
Algebraic（`multiply_perturbation_expansion`）。

## MOD₃ `2n - 3` 下界的结构

`Mod3GateElimination.lean` 的主定理：

```lean
theorem modThree_cost_lower_bound (inputCount : Nat) :
    ∀ (program : GeneralProgram inputCount) (output : WireLiteral) (residue : Fin 3),
      program.Computes output (modThree residue) → 2 * inputCount - 3 ≤ program.cost
```

证明分层：

1. `paidReadIndices`/`paidReadCount_eq_card`：把“计费读取计数”桥接到下标 `Finset`，
   并由 `paidReadIndices_card_le_one_elim` 得到“计数为一则只有首门读取”；
2. `exists_distinct_wire_sources_of_paid`：计费首门的两个源是不同线号的线引用；
3. `threeStateInputs` + `inputWeight_threeStateInputs`：三态 `(false,false)`、
   `(false,true)`、`(true,true)` 加一个自由尾部比特，重量为 `0,1,2` 加位移；
   由于三态两两重量模三互异，`exists_bit_residue_separation` 给出区分位移；
4. `wires_agree_of_isolated_first_pair`：首门之外不读两个输入时，两组一致赋值
   只需在首门输出与其余输入上一致，就在所有门输出上一致（强归纳 + `evaluate_congr`）；
5. `literal_not_modThree` / `not_computes_of_literal_input`：常量或单输入线字面量
   不能实现 `MOD₃`；这同时覆盖基例和输出直接引用输入线的退化情形；
6. `not_computes_of_isolated_pair`：首门隔离两个输入时程序不能计算 `MOD₃`；
7. 主归纳：`normalize` 后全计费；首门两个输入中必有一个被至少两个计费门读取，
   否则落入第 6 条矛盾；固定该输入后 `cost_restrictAt_eq` 精确减去至少二门，
   套用归纳假设。

### `Computes` 的语义约定

`GeneralProgram.Computes` 现在**同时约束输出字面量的引用线号**：

```lean
def GeneralProgram.Computes ... : Prop :=
  (∀ index ∈ output.references, index < inputCount + program.instructions.length) ∧
  ∀ inputs, ∃ assignment, ...
```

没有这一条时，零指令程序可以用“垃圾线”伪装计算 `MOD₃`，基例会失真。
`computes_restrictAt`、`computes_eliminateGate`、`normalize` 均已随该强化更新。

### 文献对照

`MOD₃` / 奇数模的 `2n - 3` 是 Schnorr `Q_{2,3}` 类结论；Golovnev 等人综述里的
`2n - 4` 只是基例取 0 的弱化版，同一归纳可得。**不要**把目标改成 `2n - 4`。
注意 `2n - 3` 对 PARITY 在完整二元基下不成立（XOR 树只需 `n - 1` 门），
该界只针对 `MOD₃`/奇数模。

## 待办（按优先级）

1. AC⁰ 随机限制 / Switching Lemma（`ParityAC0.lean` 仍是桩）。
   已完成底座：
   - `Ac0Formula.lean`：无界扇入公式语法、深度/规模/输入集合、限制化简与求值一致性；
   - `CnfDnfDecisionTree.lean`：DNF 限制、判定树、规范判定树 `canonicalTree`（燃料式定义）、
     正确性 `canonicalTree_correct`、高度上界 `canonicalTree_height_le`；
   - `DecisionTreeNormalForm.lean`：高度 `t` 的判定树 ⇒ 宽度 `t` 的 DNF `toDnf` 与 CNF `toCnf`；
   - `SwitchingLemmaSetup.lean`：`RandomRestriction`（自由集 + 全变量固定值，无证明负担）、
     限制求值、坏限制 `Dnf.IsBad`、路径提取 `DecisionTree.findPath` 及长度/存在性引理；
   - `SwitchingLemmaLiveTerms.lean`：`Term.FalsifiedBy`、`firstLive`（首个未否证项）、
     自由文字表 `freeWithPositions`（文字 + 原始位置）及其化简对应；
   - `SwitchingLemmaFullTree.lean`：**全查询规范判定树** `fullTree`（每项全部文字依次查询，
     否证分支进入死链并接上后续 DNF），语义正确性 `fullTree_evaluate`；
   - `SwitchingLemmaFullTreeQueries.lean`：查询变量集合 `Queries`、`AllFreeUnder`、
     `fullTreeAux_queries_free`（只查询限制下的自由变量）；
   - `SwitchingLemmaFullTreeNodup.lean`：`Separated` 结构条件、`fullTree_nodup_path`
     （路径变量两两不同）、`graft_*_queries_avoid`；
   - `SwitchingLemmaFullTreeChunks.lean`：`updateAll` 与 `findPath` 的**块分解**
     （前 `|T|` 个条目恰为项的全部文字，其后进入按块赋值限制的后续 DNF 树）；
   - `SwitchingLemmaComposition.lean`：限制复合律 `Dnf.restrictAt_restrictAt`。
   下一步：
   a) ~~路径变量都在 `ρ.free` 中且两两不同~~（已完成：`path_variables_free`、`path_variables_nodup`；
      全查询树版本见 `fullTree_nodup_path` + `fullTreeAux_queries_free`）；
   b) ~~限制族基数 `|{ρ | freeCount ρ = ℓ}| = C(n,ℓ)·2^n`~~（已完成：
      `card_restrictionFamily`；像限制 `RandomRestriction.image` 的自由数见 `freeCount_image`）；
   c) Razborov/Beame 编码：坏限制 ↦（把路径变量固定为满足值的像限制，位置/取值/块尾建议），
      证明单射并做二项式比值估计，得到坏限制比例 `< (4w)^d` 型界；
      建议按块（项）分组，建议值编码为 `位置 < w × 路径取值 × 块尾位`（每步 4w 种）；
   d) 公式逐层降深并套用宽度下界。
2. 其他包剩余 Phase 1 桩：Query `BakerGillSolovay`/`GroverBBBV`；SpaceTime `TimeSpaceTradeoff`；
   Algebraic `MorgensternFFT`/`NisanVBP`/`MatrixMultiplication`；Interactive `BLRTest`/`PCP`；
   Quantum `GottesmanKnell`/`QNC0`/`TGateLowerBound`；Barriers `Relativization`/`NaturalProofs`/`Algebrization`。

## 规范与坑

- 禁止 `sorry`/`admit`/`axiom`；注释中文、标识符英文；公开名避免缩写。
- 按逻辑块提交，commit message 全英文、不含冒号；当前未推送。
- `partial` 是 Lean 保留字，变量名不能用。
- Lean 4.36 无 `Bool.true_ne_false`（只有 `Bool.false_ne_true`）；需要时用
  `Bool.false_ne_true h.symm`。
- `unfold ... at h ⊢` 在目标已被 `intro` 展开后会失败，只展开所需假设。
- 本环境支持 `push Not at h`（新的 `push_neg` 写法）。
- `List.mem_toFinset` / `List.mem_map` 需显式给出构造，不要对并集目标用匿名构造子。
- 本版本无 `List.get_append`/`List.get_append_left`；take/drop/map 拼接的 `.get`
  手术直接 `grind` 可解。
- 把长度等式 `rw` 进类型含 `Fin <该长度>` 的假设会报 motive not type correct；
  改为提供长度不等式让 `omega` 直接推。
- 按结构体模式匹配的 def（如 `substituteWire`）要把被匹配参数放第一位，否则
  `simp only [def]` 不归约。
- `refine ⟨by tac, by tac⟩` 逗号解析失败；用 `refine ⟨?_, ?_⟩` 加项目符号。
- 定理陈述里误用 Unicode 减号 `−` 会报 expected token；一律用 ASCII `-`。
- `List.get_cons_succ` 对 `(a :: as).get i.succ` **不能** `rw`/`simp`（`Fin.succ`
  不是语法上的 `⟨i + 1, _⟩`）；对求和先用 `Fin.sum_univ_succ`，随后两侧
  `rfl` 即闭合（get 项定义相等）。
- `have x : T := v` 建立的局部假设**不透明**，`x.val` 不会 zeta 归约；
  需要定义透明时用 `let x : T := v`（例如 `let first : Fin ... := ⟨0, _⟩`）。
- `namespace` 关闭后名字不再非限定可见；跨节复用要 `open` 或写全限定名。
- 递归结构的 `List.filter` 长度与下标 `Finset` 基数之间的桥接：
  `length_filter_eq_card_indices` 可直接复用。
