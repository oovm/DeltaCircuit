/-
# 首门之后的输入隔离

本文件把 MOD₃ 的三态碰撞论证接到显式直线程序：

* 第 `i` 条指令的两个源线编号都小于 `inputCount + i`，所以程序是 DAG；
* 首门读取输入 `0, 1`；
* 后续门不再直接读取输入 `0, 1`。

若两组输入只在 `0, 1` 上不同，并且首门输出相同，则所有后续门的赋值相同。
因此整个程序的输出不可能区分这两组输入。结合 `Mod3.lean` 的尾部选择，
得到：满足这种单通道隔离的程序不能计算 MOD₃。
-/
import DeltaCircuitBooleanComplexity.Mod3

namespace DeltaCircuit.BooleanComplexity

/-- 一条二元门指令，源线由全局编号给出。 -/
structure BinaryInstruction where
  operation : BinaryBooleanOperation
  left : Nat
  right : Nat

namespace BinaryInstruction

/-- 指令的两个源线。 -/
def sources (instruction : BinaryInstruction) : List Nat :=
  [instruction.left, instruction.right]

/-- 在完整线赋值下计算输出。 -/
def evaluate (instruction : BinaryInstruction) (assignment : Nat → Bool) : Bool :=
  instruction.operation.evaluate (assignment instruction.left) (assignment instruction.right)

end BinaryInstruction

/-- 二元直线程序；第 `i` 条指令的输出线为 `inputCount + i`。 -/
structure BooleanProgram (inputCount : Nat) where
  instructions : List BinaryInstruction
  wellFormed : ∀ (i : Fin instructions.length) (source : Nat),
    source ∈ (instructions.get i).sources → source < inputCount + i.val

namespace BooleanProgram

variable {tailCount : Nat}

/-- 程序赋值与所有门方程一致。 -/
def Consistent (program : BooleanProgram inputCount) (assignment : Nat → Bool) : Prop :=
  ∀ i : Fin program.instructions.length,
    assignment (inputCount + i.val) = (program.instructions.get i).evaluate assignment

/-- 两组输入在尾部位置 `2, …` 上一致。 -/
def TailAgreement (left right : Nat → Bool) : Prop :=
  ∀ index, 2 ≤ index → index < tailCount + 2 → left index = right index

/-- 首门之后不再直接读取输入 `0` 或 `1`。 -/
def LaterGatesAvoidPair (program : BooleanProgram (tailCount + 2)) : Prop :=
  ∀ i : Fin program.instructions.length, i.val ≠ 0 →
    ∀ source ∈ (program.instructions.get i).sources, 2 ≤ source

/-- 读取某根线的门集合。按门去重，不按出现次数。 -/
def fanoutIndices (program : BooleanProgram inputCount) (wire : Nat) :
    Finset (Fin program.instructions.length) :=
  Finset.univ.filter fun i => wire ∈ (program.instructions.get i).sources

/-- 读取某根线的门数。 -/
def fanout (program : BooleanProgram inputCount) (wire : Nat) : Nat :=
  (program.fanoutIndices wire).card

/-- 扇出不超过一时，读取同一根线的门至多一个。 -/
theorem eq_of_fanout_le_one (program : BooleanProgram inputCount) (wire : Nat)
    (bound : program.fanout wire ≤ 1)
    {i j : Fin program.instructions.length}
    (readsI : wire ∈ (program.instructions.get i).sources)
    (readsJ : wire ∈ (program.instructions.get j).sources) : i = j := by
  by_contra different
  have memberI : i ∈ program.fanoutIndices wire := by
    simpa [fanoutIndices] using readsI
  have memberJ : j ∈ program.fanoutIndices wire := by
    simpa [fanoutIndices] using readsJ
  have pairSubset : ({i, j} : Finset (Fin program.instructions.length)) ⊆
      program.fanoutIndices wire := by
    intro k member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl
    · exact memberI
    · exact memberJ
  have pairCard : ({i, j} : Finset (Fin program.instructions.length)).card = 2 := by
    simp [different]
  have pairBound := Finset.card_le_card pairSubset
  have boundCard : (program.fanoutIndices wire).card ≤ 1 := by
    simpa [fanout] using bound
  omega

/-- 若首门输出相同且尾部一致，则所有后续门输出也相同。 -/
theorem all_gate_outputs_equal_of_first_collision
    (program : BooleanProgram (tailCount + 2))
    (avoidPair : program.LaterGatesAvoidPair)
    (leftAssignment rightAssignment : Nat → Bool)
    (leftConsistent : program.Consistent leftAssignment)
    (rightConsistent : program.Consistent rightAssignment)
    (tailAgreement : TailAgreement (tailCount := tailCount) leftAssignment rightAssignment)
    (firstCollision : leftAssignment (tailCount + 2) = rightAssignment (tailCount + 2)) :
    ∀ i : Fin program.instructions.length,
      leftAssignment (tailCount + 2 + i.val) = rightAssignment (tailCount + 2 + i.val) := by
  have propagation : ∀ index, index < program.instructions.length →
      leftAssignment (tailCount + 2 + index) =
        rightAssignment (tailCount + 2 + index) := by
    intro index
    induction index using Nat.strong_induction_on with
    | ind index inductionHypothesis =>
        intro indexValid
        let current : Fin program.instructions.length := ⟨index, indexValid⟩
        by_cases zero : index = 0
        · subst zero
          simpa using firstCollision
        · have sourceEquality : ∀ source ∈ (program.instructions.get current).sources,
              leftAssignment source = rightAssignment source := by
            intro source sourceMember
            have sourceValid := program.wellFormed current source sourceMember
            by_cases sourceIsInput : source < tailCount + 2
            · exact tailAgreement source
                (avoidPair current zero source sourceMember) sourceIsInput
            · have sourceIsGate : tailCount + 2 ≤ source := by omega
              let predecessor := source - (tailCount + 2)
              have sourceDecomposition : source = tailCount + 2 + predecessor := by omega
              have predecessorLess : predecessor < index := by
                have currentValue : current.val = index := rfl
                omega
              have predecessorValid : predecessor < program.instructions.length := by
                omega
              rw [sourceDecomposition]
              exact inductionHypothesis predecessor predecessorLess predecessorValid
          have leftEquation := leftConsistent current
          have rightEquation := rightConsistent current
          rw [leftEquation, rightEquation]
          unfold BinaryInstruction.evaluate
          rw [sourceEquality (program.instructions.get current).left
              (by simp [BinaryInstruction.sources]),
            sourceEquality (program.instructions.get current).right
              (by simp [BinaryInstruction.sources])]
  intro i
  exact propagation i.val i.isLt

/-- 由前两位 `a,b` 与尾部函数构造完整输入线赋值。 -/
def inputAssignment (a b : Bool) (tail : Fin tailCount → Bool) : Nat → Bool :=
  fun index =>
    if zero : index = 0 then a
    else if one : index = 1 then b
    else if h : index < tailCount + 2 then
      tail ⟨index - 2, by omega⟩
    else false

@[simp] theorem inputAssignment_zero (a b : Bool) (tail : Fin tailCount → Bool) :
    inputAssignment a b tail 0 = a := by simp [inputAssignment]

@[simp] theorem inputAssignment_one (a b : Bool) (tail : Fin tailCount → Bool) :
    inputAssignment a b tail 1 = b := by simp [inputAssignment]

theorem inputAssignment_pairValues (a b : Bool) (tail : Fin tailCount → Bool)
    (index : Fin (tailCount + 2)) :
    inputAssignment a b tail index.val = pairValues a b tail index := by
  unfold inputAssignment pairValues
  split_ifs with zero one inRange
  · have indexZero : index = 0 := Fin.ext zero
    subst indexZero
    rfl
  · have indexOne : index.val = 1 := by omega
    have : index = 1 := Fin.ext indexOne
    subst this
    rfl
  · have indexValue : index.val = (index.val - 2) + 2 := by omega
    let tailIndex : Fin tailCount := ⟨index.val - 2, by omega⟩
    have indexEquality : index = tailIndex.succ.succ := by
      apply Fin.ext
      exact indexValue
    have pairTailValue : pairValues a b tail index = tail tailIndex := by
      change Fin.cases a (Fin.cases b tail) index = tail tailIndex
      simp only [indexEquality]
      rfl
    exact pairTailValue.symm
  · omega

theorem inputAssignment_tailAgreement (a b c d : Bool)
    (tail : Fin tailCount → Bool) :
    TailAgreement (tailCount := tailCount)
      (inputAssignment a b tail) (inputAssignment c d tail) := by
  intro index atLeastTwo inRange
  have notZero : index ≠ 0 := by omega
  have notOne : index ≠ 1 := by omega
  simp [inputAssignment, notZero, notOne, inRange]

/-- 若程序所有输出线都在末尾门，则首门碰撞使最终输出相同。 -/
theorem output_equal_of_first_collision
    (program : BooleanProgram (tailCount + 2))
    (avoidPair : program.LaterGatesAvoidPair)
    (leftAssignment rightAssignment : Nat → Bool)
    (leftConsistent : program.Consistent leftAssignment)
    (rightConsistent : program.Consistent rightAssignment)
    (tailAgreement : TailAgreement (tailCount := tailCount) leftAssignment rightAssignment)
    (firstCollision : leftAssignment (tailCount + 2) = rightAssignment (tailCount + 2))
    {outputIndex : Nat} (outputValid : outputIndex < program.instructions.length) :
    leftAssignment (tailCount + 2 + outputIndex) =
      rightAssignment (tailCount + 2 + outputIndex) :=
  program.all_gate_outputs_equal_of_first_collision avoidPair
    leftAssignment rightAssignment leftConsistent rightConsistent tailAgreement firstCollision
    ⟨outputIndex, outputValid⟩

/-- 首门读取 `0, 1` 时，其输出只由前两位决定，与尾部无关。 -/
theorem firstOutput_independent_of_tail
    (program : BooleanProgram (tailCount + 2))
    (zeroValid : 0 < program.instructions.length)
    (firstGateLeft : (program.instructions.get ⟨0, zeroValid⟩).left = 0)
    (firstGateRight : (program.instructions.get ⟨0, zeroValid⟩).right = 1)
    (assign : (Bool × Bool) → (Fin tailCount → Bool) → (Nat → Bool))
    (assign_consistent : ∀ a b tail, program.Consistent (assign (a, b) tail))
    (assign_inputs : ∀ a b tail index,
      assign (a, b) tail index = inputAssignment a b tail index)
    (a b : Bool) (tail : Fin tailCount → Bool) :
    assign (a, b) tail (tailCount + 2) =
      (program.instructions.get ⟨0, zeroValid⟩).operation.evaluate a b := by
  have consistency := assign_consistent a b tail ⟨0, zeroValid⟩
  have firstEquation : assign (a, b) tail (tailCount + 2) =
      (program.instructions.get ⟨0, zeroValid⟩).evaluate (assign (a, b) tail) := by
    simpa using consistency
  rw [firstEquation]
  unfold BinaryInstruction.evaluate
  rw [firstGateLeft, firstGateRight, assign_inputs a b tail 0,
    assign_inputs a b tail 1, inputAssignment_zero, inputAssignment_one]

/-- 一对特定状态若在首门相撞，则与 MOD₃ 的区分尾部和输出正确性矛盾。 -/
theorem modThree_collision_contradiction
    (program : BooleanProgram (tailCount + 2))
    (avoidPair : program.LaterGatesAvoidPair)
    (residue : Fin 3) (outputIndex : Nat)
    (outputValid : outputIndex < program.instructions.length)
    (zeroValid : 0 < program.instructions.length)
    (firstGateLeft : (program.instructions.get ⟨0, zeroValid⟩).left = 0)
    (firstGateRight : (program.instructions.get ⟨0, zeroValid⟩).right = 1)
    (assign : (Bool × Bool) → (Fin tailCount → Bool) → (Nat → Bool))
    (assign_consistent : ∀ a b tail, program.Consistent (assign (a, b) tail))
    (assign_inputs : ∀ a b tail index,
      assign (a, b) tail index = inputAssignment a b tail index)
    (correct : ∀ a b tail,
      assign (a, b) tail (tailCount + 2 + outputIndex) =
        modThree residue (pairValues a b tail))
    (a b c d : Bool) (tail : Fin tailCount → Bool)
    (sameGate : (program.instructions.get ⟨0, zeroValid⟩).operation.evaluate a b =
      (program.instructions.get ⟨0, zeroValid⟩).operation.evaluate c d)
    (different : modThree residue (pairValues a b tail) ≠
      modThree residue (pairValues c d tail)) : False := by
  have firstLeft := program.firstOutput_independent_of_tail zeroValid
    firstGateLeft firstGateRight assign assign_consistent assign_inputs a b tail
  have firstRight := program.firstOutput_independent_of_tail zeroValid
    firstGateLeft firstGateRight assign assign_consistent assign_inputs c d tail
  have firstCollision : assign (a, b) tail (tailCount + 2) =
      assign (c, d) tail (tailCount + 2) := by
    rw [firstLeft, firstRight, sameGate]
  have tailAgreement := inputAssignment_tailAgreement a b c d tail
  have liftedTailAgreement : TailAgreement (tailCount := tailCount)
      (assign (a, b) tail) (assign (c, d) tail) := by
    intro index inRange atLeastTwo
    rw [assign_inputs a b tail index, assign_inputs c d tail index]
    exact tailAgreement index inRange atLeastTwo
  have outputSame := program.output_equal_of_first_collision avoidPair
    (assign (a, b) tail) (assign (c, d) tail)
    (assign_consistent a b tail) (assign_consistent c d tail)
    liftedTailAgreement firstCollision outputValid
  have firstCorrect := correct a b tail
  have secondCorrect := correct c d tail
  rw [outputSame] at firstCorrect
  rw [firstCorrect] at secondCorrect
  exact different secondCorrect

/-- 首门独占两个输入且后续不再直接读取它们时，程序不能计算 MOD₃。 -/
theorem modThree_not_computed_with_isolated_first_gate
    (program : BooleanProgram (tailCount + 2))
    (avoidPair : program.LaterGatesAvoidPair)
    (positive : 0 < tailCount) (residue : Fin 3)
    (outputIndex : Nat) (outputValid : outputIndex < program.instructions.length)
    (zeroValid : 0 < program.instructions.length)
    (firstGateLeft : (program.instructions.get ⟨0, zeroValid⟩).left = 0)
    (firstGateRight : (program.instructions.get ⟨0, zeroValid⟩).right = 1)
    (assign : (Bool × Bool) → (Fin tailCount → Bool) → (Nat → Bool))
    (assign_consistent : ∀ a b tail, program.Consistent (assign (a, b) tail))
    (assign_inputs : ∀ a b tail index,
      assign (a, b) tail index = inputAssignment a b tail index)
    (correct : ∀ a b tail,
      assign (a, b) tail (tailCount + 2 + outputIndex) =
        modThree residue (pairValues a b tail)) : False := by
  let operation := (program.instructions.get ⟨0, zeroValid⟩).operation.evaluate
  by_cases zeroOne : operation false false = operation false true
  · obtain ⟨tail, different⟩ := exists_tail_modThree_pair_00_01 positive residue
    exact program.modThree_collision_contradiction avoidPair residue outputIndex
      outputValid zeroValid firstGateLeft firstGateRight assign assign_consistent
      assign_inputs correct false false false true tail zeroOne different
  · by_cases zeroTwo : operation false false = operation true true
    · obtain ⟨tail, different⟩ := exists_tail_modThree_pair_00_11 positive residue
      exact program.modThree_collision_contradiction avoidPair residue outputIndex
        outputValid zeroValid firstGateLeft firstGateRight assign assign_consistent
        assign_inputs correct false false true true tail zeroTwo different
    · have oneTwo : operation false true = operation true true := by
        cases first : operation false false <;>
          cases second : operation false true <;>
          cases third : operation true true
        all_goals simp only [first, second, third] at zeroOne zeroTwo
        all_goals simp_all
      obtain ⟨tail, different⟩ := exists_tail_modThree_pair_01_11 positive residue
      exact program.modThree_collision_contradiction avoidPair residue outputIndex
        outputValid zeroValid firstGateLeft firstGateRight assign assign_consistent
        assign_inputs correct false true true true tail oneTwo different

/--
首门读取输入 `0, 1` 时，这两个输入至少有一个扇出不少于二。

这是门消除归纳的局部起点：若两者扇出都不超过一，首门之后就没有门再读取它们，
程序只能通过首门的一个输出比特感知它们，与 MOD₃ 的三态障碍矛盾。
-/
theorem first_gate_input_fanout_at_least_two
    (program : BooleanProgram (tailCount + 2))
    (positive : 0 < tailCount) (residue : Fin 3)
    (outputIndex : Nat) (outputValid : outputIndex < program.instructions.length)
    (zeroValid : 0 < program.instructions.length)
    (firstGateLeft : (program.instructions.get ⟨0, zeroValid⟩).left = 0)
    (firstGateRight : (program.instructions.get ⟨0, zeroValid⟩).right = 1)
    (assign : (Bool × Bool) → (Fin tailCount → Bool) → (Nat → Bool))
    (assign_consistent : ∀ a b tail, program.Consistent (assign (a, b) tail))
    (assign_inputs : ∀ a b tail index,
      assign (a, b) tail index = inputAssignment a b tail index)
    (correct : ∀ a b tail,
      assign (a, b) tail (tailCount + 2 + outputIndex) =
        modThree residue (pairValues a b tail)) :
    2 ≤ program.fanout 0 ∨ 2 ≤ program.fanout 1 := by
  by_contra notLarge
  push Not at notLarge
  obtain ⟨boundZero, boundOne⟩ := notLarge
  have avoidPair : program.LaterGatesAvoidPair := by
    intro i notFirst source sourceMember
    by_contra notAtLeastTwo
    push Not at notAtLeastTwo
    have sourceCases : source = 0 ∨ source = 1 := by omega
    rcases sourceCases with sourceZero | sourceOne
    · subst sourceZero
      have firstReads : 0 ∈ (program.instructions.get ⟨0, zeroValid⟩).sources := by
        unfold BinaryInstruction.sources
        rw [firstGateLeft]
        exact List.mem_cons_self
      have same := program.eq_of_fanout_le_one 0 (by omega) firstReads sourceMember
      have valueEquality : i.val = 0 := by
        simpa using (congrArg Fin.val same).symm
      exact notFirst valueEquality
    · subst sourceOne
      have firstReads : 1 ∈ (program.instructions.get ⟨0, zeroValid⟩).sources := by
        unfold BinaryInstruction.sources
        rw [firstGateRight]
        exact List.mem_cons_of_mem _ (List.mem_singleton_self 1)
      have same := program.eq_of_fanout_le_one 1 (by omega) firstReads sourceMember
      have valueEquality : i.val = 0 := by
        simpa using (congrArg Fin.val same).symm
      exact notFirst valueEquality
  exact program.modThree_not_computed_with_isolated_first_gate avoidPair positive
    residue outputIndex outputValid zeroValid firstGateLeft firstGateRight assign
    assign_consistent assign_inputs correct

end BooleanProgram

end DeltaCircuit.BooleanComplexity
