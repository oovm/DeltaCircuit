/-
# MOD₃ 的门消除下界

本文件证明：计算 `MOD₃` 剩余类判定的通用二元直线程序至少需要 `2n - 3`
个计费门，其中 `n` 是输入个数。

证明路线：

1. `normalize` 把任意程序化为全计费程序，代价不增；
2. 全计费程序的首门读取两个不同的输入线；
3. 若这两个输入中某个被至少两个计费门读取，就固定该输入并归纳；
4. 否则首门是唯一读取这两个输入的门。三态输入 `(false,false)`、
   `(false,true)`、`(true,true)` 给出重量 `0,1,2`，再加上一个尾部比特的
   位移，可以让首门碰撞的两个状态被 `MOD₃` 区分，与传播矛盾。

关键点是：三态两两重量模三互异，因此不需要额外的尾部选择技巧；
`2n - 3` 只对奇数模成立，PARITY 在完整二元基下不成立。
-/
import DeltaCircuitBooleanComplexity.Mod3Restriction

namespace DeltaCircuit.BooleanComplexity

namespace GeneralProgram

variable {inputCount : Nat}

/-- 读取给定线的计费门下标集合。 -/
def paidReadIndices (program : GeneralProgram inputCount) (wire : Nat) :
    Finset (Fin program.instructions.length) :=
  Finset.univ.filter fun i =>
    ((program.instructions.get i).paid && decide (wire ∈ (program.instructions.get i).references)) = true

/-- 列表过滤的长度等于满足谓词的下标集合大小。 -/
theorem length_filter_eq_card_indices {α : Type*} (list : List α) (predicate : α → Bool) :
    (list.filter predicate).length =
      (Finset.univ.filter fun i : Fin list.length => predicate (list.get i) = true).card := by
  induction list with
  | nil => simp
  | cons head tail inductionHypothesis =>
      have step : (Finset.univ.filter fun i : Fin (head :: tail).length =>
          predicate ((head :: tail).get i) = true).card =
          (if predicate head then 1 else 0) +
            (Finset.univ.filter fun i : Fin tail.length =>
              predicate (tail.get i) = true).card := by
        rw [Finset.card_filter, Finset.card_filter]
        show (∑ i : Fin (tail.length + 1),
            (if predicate ((head :: tail).get i) = true then 1 else 0)) = _
        rw [Fin.sum_univ_succ]
        rfl
      rw [step, ← inductionHypothesis, List.filter_cons]
      by_cases headPredicate : predicate head
      · simp [headPredicate]
        omega
      · simp [headPredicate]

/-- 计费读取计数等于对应下标集合的大小。 -/
theorem paidReadCount_eq_card (program : GeneralProgram inputCount) (wire : Nat) :
    program.paidReadCount wire = (program.paidReadIndices wire).card := by
  unfold GeneralProgram.paidReadCount GeneralProgram.paidReadIndices
  exact length_filter_eq_card_indices program.instructions
    (fun instruction => instruction.paid && decide (wire ∈ instruction.references))

/-- 计费读取计数不超过总代价。 -/
theorem paidReadCount_le_cost (program : GeneralProgram inputCount) (wire : Nat) :
    program.paidReadCount wire ≤ program.cost := by
  unfold GeneralProgram.paidReadCount GeneralProgram.cost
  exact length_filter_le_of_imp program.instructions (fun instruction => instruction.paid)
    (fun instruction => instruction.paid && decide (wire ∈ instruction.references))
    (fun instruction _ paidAndReading => (Bool.and_eq_true ..).mp paidAndReading |>.1)

/-- 下标集合至多一个元素时，其中任意两个元素相等。 -/
theorem paidReadIndices_card_le_one_elim (program : GeneralProgram inputCount) (wire : Nat)
    (cardBound : (program.paidReadIndices wire).card ≤ 1)
    {i j : Fin program.instructions.length}
    (memberI : i ∈ program.paidReadIndices wire)
    (memberJ : j ∈ program.paidReadIndices wire) : i = j := by
  by_contra different
  have pairSubset : ({i, j} : Finset (Fin program.instructions.length)) ⊆
      program.paidReadIndices wire := by
    intro k member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl
    · exact memberI
    · exact memberJ
  have pairCard : ({i, j} : Finset (Fin program.instructions.length)).card = 2 := by
    simp [different]
  have pairBound := Finset.card_le_card pairSubset
  omega

/-- 计费读取计数为一时，除首门之外没有门读取该线。 -/
theorem reads_only_first_of_paidReadCount (program : GeneralProgram inputCount) (wire : Nat)
    (allPaid : ∀ instruction ∈ program.instructions, instruction.paid = true)
    (countOne : program.paidReadCount wire = 1)
    {first : Fin program.instructions.length}
    (firstReads : wire ∈ (program.instructions.get first).references)
    {other : Fin program.instructions.length}
    (otherReads : wire ∈ (program.instructions.get other).references) : other = first := by
  have memberFirst : first ∈ program.paidReadIndices wire := by
    rw [GeneralProgram.paidReadIndices]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ first, ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨allPaid _ (List.get_mem ..), ?_⟩
    rw [decide_eq_true_eq]
    exact firstReads
  have memberOther : other ∈ program.paidReadIndices wire := by
    rw [GeneralProgram.paidReadIndices]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ other, ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨allPaid _ (List.get_mem ..), ?_⟩
    rw [decide_eq_true_eq]
    exact otherReads
  have cardBound : (program.paidReadIndices wire).card ≤ 1 := by
    have equality := paidReadCount_eq_card program wire
    omega
  exact paidReadIndices_card_le_one_elim program wire cardBound memberOther memberFirst

/-- 计费指令的两个源都是不同线号的线引用。 -/
theorem exists_distinct_wire_sources_of_paid {instruction : GeneralInstruction}
    (paid : instruction.paid = true) :
    ∃ (leftIndex rightIndex : Nat) (leftNegated rightNegated : Bool),
      leftIndex ≠ rightIndex ∧
        instruction.left = WireLiteral.wire leftIndex leftNegated ∧
        instruction.right = WireLiteral.wire rightIndex rightNegated := by
  obtain ⟨operation, left, right⟩ := instruction
  cases left with
  | constant constantLeft =>
      simp [GeneralInstruction.paid] at paid
  | wire leftIndex leftNegated =>
      cases right with
      | constant constantRight =>
          simp [GeneralInstruction.paid] at paid
      | wire rightIndex rightNegated =>
          have distinct : leftIndex ≠ rightIndex := by
            simpa [GeneralInstruction.paid] using paid
          exact ⟨leftIndex, rightIndex, leftNegated, rightNegated, distinct, rfl, rfl⟩

/-- 三态输入：两个指定位置取 `first, second`，第三个位置取 `bit`，其余取假。 -/
def threeStateInputs (position other tail : Fin inputCount)
    (first second bit : Bool) : Fin inputCount → Bool :=
  fun index =>
    if index = position then first
    else if index = other then second
    else if index = tail then bit
    else false

/-- 三态输入的重量恰为三个布尔值的重量之和。 -/
theorem inputWeight_threeStateInputs (position other tail : Fin inputCount)
    (positionOther : position ≠ other) (positionTail : position ≠ tail)
    (otherTail : other ≠ tail) (first second bit : Bool) :
    inputWeight (threeStateInputs position other tail first second bit) =
      (if first then 1 else 0) + (if second then 1 else 0) + (if bit then 1 else 0) := by
  unfold inputWeight threeStateInputs
  have subset : ({position, other, tail} : Finset (Fin inputCount)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have zeroOff : ∀ index ∈ (Finset.univ : Finset (Fin inputCount)),
      index ∉ ({position, other, tail} : Finset (Fin inputCount)) →
      (if (if index = position then first
           else if index = other then second
           else if index = tail then bit
           else false) then 1 else 0) = 0 := by
    intro index _ notMember
    have notPosition : index ≠ position := by
      intro same
      exact notMember (by simp [same])
    have notOther : index ≠ other := by
      intro same
      exact notMember (by simp [same])
    have notTail : index ≠ tail := by
      intro same
      exact notMember (by simp [same])
    simp [notPosition, notOther, notTail]
  rw [← Finset.sum_subset subset zeroOff]
  rw [Finset.sum_insert (by simp [positionOther, positionTail])]
  rw [Finset.sum_insert (by simp [otherTail])]
  rw [Finset.sum_singleton]
  simp [positionOther.symm, positionTail.symm, otherTail.symm]
  omega

/-- 两组三态输入在 `position, other` 之外一致。 -/
theorem threeStateInputs_agree_of_ne (position other tail : Fin inputCount)
    (first second third fourth : Bool) (bit : Bool) {index : Fin inputCount}
    (notPosition : index ≠ position) (notOther : index ≠ other) :
    threeStateInputs position other tail first second bit index =
      threeStateInputs position other tail third fourth bit index := by
  simp [threeStateInputs, notPosition, notOther]

/-- 两个不同的三进制剩余类，总能用 `0` 或 `1` 的位移把判定结果分开。 -/
theorem exists_bit_residue_separation {leftValue rightValue residue : Nat}
    (leftBound : leftValue < 3) (rightBound : rightValue < 3) (residueBound : residue < 3)
    (different : leftValue ≠ rightValue) :
    ∃ bit : Bool,
      decide ((leftValue + (if bit then 1 else 0)) % 3 = residue) ≠
        decide ((rightValue + (if bit then 1 else 0)) % 3 = residue) := by
  interval_cases leftValue <;> interval_cases rightValue <;> interval_cases residue <;>
    first
      | (exfalso; exact absurd rfl different)
      | exact ⟨false, by decide⟩
      | exact ⟨true, by decide⟩

/-- 两组一致赋值在输入位置（除 `p, q`）与首门输出一致时，在所有门输出上一致。 -/
theorem wires_agree_of_isolated_first_pair (program : GeneralProgram inputCount)
    (left right : Nat → Bool)
    (leftConsistent : program.Consistent left)
    (rightConsistent : program.Consistent right)
    (p q : Nat)
    (inputAgreement : ∀ index, index < inputCount → index ≠ p → index ≠ q →
      left index = right index)
    (isolated : ∀ i : Fin program.instructions.length, i.val ≠ 0 →
      p ∉ (program.instructions.get i).references ∧
        q ∉ (program.instructions.get i).references)
    (firstAgreement : left (inputCount + 0) = right (inputCount + 0)) :
    ∀ i : Fin program.instructions.length,
      left (inputCount + i.val) = right (inputCount + i.val) := by
  have propagation : ∀ index, index < program.instructions.length →
      left (inputCount + index) = right (inputCount + index) := by
    intro index
    induction index using Nat.strong_induction_on with
    | ind index inductionHypothesis =>
        intro indexValid
        by_cases zero : index = 0
        · subst zero
          simpa using firstAgreement
        · let current : Fin program.instructions.length := ⟨index, indexValid⟩
          have sourceAgreement : ∀ source ∈ (program.instructions.get current).references,
              left source = right source := by
            intro source member
            have sourceBound := program.wellFormed current source member
            have currentValue : current.val = index := rfl
            rw [currentValue] at sourceBound
            by_cases isInput : source < inputCount
            · have notP : source ≠ p := by
                intro same
                exact (isolated current zero).1 (same ▸ member)
              have notQ : source ≠ q := by
                intro same
                exact (isolated current zero).2 (same ▸ member)
              exact inputAgreement source isInput notP notQ
            · have isGate : inputCount ≤ source := by omega
              let predecessor := source - inputCount
              have decomposition : source = inputCount + predecessor := by omega
              have predecessorLess : predecessor < index := by
                omega
              have predecessorValid : predecessor < program.instructions.length := by omega
              rw [decomposition]
              exact inductionHypothesis predecessor predecessorLess predecessorValid
          have leftEquation := leftConsistent current
          have rightEquation := rightConsistent current
          rw [leftEquation, rightEquation]
          exact GeneralInstruction.evaluate_congr left right sourceAgreement
  intro i
  exact propagation i.val i.isLt

end GeneralProgram

open GeneralProgram

/-- 所有输入取假。 -/
def allFalseInputs {inputCount : Nat} : Fin inputCount → Bool := fun _ => false

/-- 恰有一个输入取真。 -/
def singleTrueInputs {inputCount : Nat} (position : Fin inputCount) : Fin inputCount → Bool :=
  fun index => decide (index = position)

/-- 恰有两个不同输入取真。 -/
def pairTrueInputs {inputCount : Nat} (position other : Fin inputCount) :
    Fin inputCount → Bool :=
  fun index => decide (index = position) || decide (index = other)

@[simp] theorem inputWeight_allFalseInputs {inputCount : Nat} :
    inputWeight (allFalseInputs (inputCount := inputCount)) = 0 := by
  simp [inputWeight, allFalseInputs]

theorem inputWeight_singleTrueInputs {inputCount : Nat} (position : Fin inputCount) :
    inputWeight (singleTrueInputs position) = 1 := by
  unfold inputWeight singleTrueInputs
  rw [Finset.sum_eq_single position]
  · simp
  · intro index _ different
    simp [different]
  · intro absent
    exact absurd (Finset.mem_univ position) absent

theorem inputWeight_pairTrueInputs {inputCount : Nat} {position other : Fin inputCount}
    (different : position ≠ other) : inputWeight (pairTrueInputs position other) = 2 := by
  unfold inputWeight pairTrueInputs
  have subset : ({position, other} : Finset (Fin inputCount)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have zeroOff : ∀ index ∈ (Finset.univ : Finset (Fin inputCount)),
      index ∉ ({position, other} : Finset (Fin inputCount)) →
      (if (decide (index = position) || decide (index = other)) then 1 else 0) = 0 := by
    intro index _ notMember
    have notPosition : index ≠ position := by
      intro same
      exact notMember (by simp [same])
    have notOther : index ≠ other := by
      intro same
      exact notMember (by simp [same])
    simp [notPosition, notOther]
  rw [← Finset.sum_subset subset zeroOff]
  rw [Finset.sum_insert (by simp [different])]
  rw [Finset.sum_singleton]
  simp [different, different.symm]

/-- 至少两个输入时，任一位置都有另一个不同位置。 -/
theorem exists_ne_of_two_le {inputCount : Nat} (atLeastTwo : 2 ≤ inputCount)
    (position : Fin inputCount) : ∃ other : Fin inputCount, other ≠ position := by
  by_contra absent
  push Not at absent
  have subset : (Finset.univ : Finset (Fin inputCount)) ⊆
      ({position} : Finset (Fin inputCount)) := by
    intro index _
    simp [absent index]
  have cardBound := Finset.card_le_card subset
  simp at cardBound
  omega

/-- 把有限输入延拓为完整线赋值，输入线之外取假。 -/
def inputExtension {inputCount : Nat} (inputs : Fin inputCount → Bool) : Nat → Bool :=
  fun index => if below : index < inputCount then inputs ⟨index, below⟩ else false

theorem inputExtension_of_lt {inputCount : Nat} (inputs : Fin inputCount → Bool)
    {index : Nat} (below : index < inputCount) :
    inputExtension inputs index = inputs ⟨index, below⟩ := by
  simp [inputExtension, below]

/-- 常量或单输入线字面量不能实现 `MOD₃`。 -/
theorem literal_not_modThree {inputCount : Nat} (atLeastTwo : 2 ≤ inputCount)
    (literal : WireLiteral) (residue : Fin 3)
    (referencesBound : ∀ index ∈ literal.references, index < inputCount) :
    ∃ inputs : Fin inputCount → Bool,
      literal.evaluate (inputExtension inputs) ≠ modThree residue inputs := by
  let firstPosition : Fin inputCount := ⟨0, by omega⟩
  let secondPosition : Fin inputCount := ⟨1, by omega⟩
  have different : firstPosition ≠ secondPosition := by
    intro same
    have valueEquality := congrArg Fin.val same
    have zeroValue : firstPosition.val = 0 := rfl
    have oneValue : secondPosition.val = 1 := rfl
    omega
  cases literal with
  | constant value =>
      obtain ⟨residueValue, residueBound⟩ := residue
      interval_cases residueValue
      · cases value
        · exact ⟨allFalseInputs, by
            simp [WireLiteral.evaluate, modThree, inputWeight_allFalseInputs]⟩
        · exact ⟨singleTrueInputs firstPosition, by
            simp [WireLiteral.evaluate, modThree, inputWeight_singleTrueInputs]⟩
      · cases value
        · exact ⟨singleTrueInputs firstPosition, by
            simp [WireLiteral.evaluate, modThree, inputWeight_singleTrueInputs]⟩
        · exact ⟨allFalseInputs, by
            simp [WireLiteral.evaluate, modThree, inputWeight_allFalseInputs]⟩
      · cases value
        · exact ⟨pairTrueInputs firstPosition secondPosition, by
            simp [WireLiteral.evaluate, modThree, inputWeight_pairTrueInputs different]⟩
        · exact ⟨singleTrueInputs firstPosition, by
            simp [WireLiteral.evaluate, modThree, inputWeight_singleTrueInputs]⟩
  | wire index negated =>
      have indexBound : index < inputCount :=
        referencesBound index (by simp [WireLiteral.references])
      let position : Fin inputCount := ⟨index, indexBound⟩
      obtain ⟨other, otherNePosition⟩ := exists_ne_of_two_le atLeastTwo position
      have positionNeOther : position ≠ other := Ne.symm otherNePosition
      obtain ⟨residueValue, residueBound⟩ := residue
      have positionValue : inputExtension (singleTrueInputs other) index = false := by
        rw [inputExtension_of_lt (singleTrueInputs other) indexBound]
        show decide (position = other) = false
        simp [positionNeOther]
      have positionValuePair : inputExtension (pairTrueInputs position other) index = true := by
        rw [inputExtension_of_lt (pairTrueInputs position other) indexBound]
        show (decide (position = position) || decide (position = other)) = true
        simp
      have positionValueSelf : inputExtension (singleTrueInputs position) index = true := by
        rw [inputExtension_of_lt (singleTrueInputs position) indexBound]
        show decide (position = position) = true
        simp
      interval_cases residueValue
      · cases negated
        · refine ⟨allFalseInputs, ?_⟩
          have value : inputExtension (allFalseInputs : Fin inputCount → Bool) index = false := by
            rw [inputExtension_of_lt (allFalseInputs (inputCount := inputCount)) indexBound]
            rfl
          rw [WireLiteral.evaluate, value, Bool.not_false]
          simp [modThree, inputWeight_allFalseInputs]
        · refine ⟨singleTrueInputs other, ?_⟩
          rw [WireLiteral.evaluate, positionValue]
          simp [modThree, inputWeight_singleTrueInputs]
      · cases negated
        · refine ⟨singleTrueInputs other, ?_⟩
          rw [WireLiteral.evaluate, positionValue]
          simp [modThree, inputWeight_singleTrueInputs]
        · refine ⟨allFalseInputs, ?_⟩
          have value : inputExtension (allFalseInputs : Fin inputCount → Bool) index = false := by
            rw [inputExtension_of_lt (allFalseInputs (inputCount := inputCount)) indexBound]
            rfl
          rw [WireLiteral.evaluate, value, Bool.not_false]
          simp [modThree, inputWeight_allFalseInputs]
      · cases negated
        · refine ⟨singleTrueInputs position, ?_⟩
          rw [WireLiteral.evaluate, positionValueSelf]
          simp [modThree, inputWeight_singleTrueInputs]
        · refine ⟨pairTrueInputs position other, ?_⟩
          rw [WireLiteral.evaluate, positionValuePair]
          simp [modThree, inputWeight_pairTrueInputs positionNeOther]

/-- 输出只引用输入线（常量或单输入线）的程序不能计算 `MOD₃`。 -/
theorem not_computes_of_literal_input {inputCount : Nat} (atLeastTwo : 2 ≤ inputCount)
    (program : GeneralProgram inputCount) (output : WireLiteral) (residue : Fin 3)
    (referencesBound : ∀ index ∈ output.references, index < inputCount) :
    ¬ program.Computes output (modThree residue) := by
  intro computes
  obtain ⟨inputs, different⟩ := literal_not_modThree atLeastTwo output residue referencesBound
  obtain ⟨assignment, agrees, consistent, correct⟩ := computes.2 inputs
  have agreement : output.evaluate assignment = output.evaluate (inputExtension inputs) :=
    WireLiteral.evaluate_congr (literal := output) assignment (inputExtension inputs)
      (fun index member => by
        rw [agrees ⟨index, referencesBound index member⟩]
        exact (inputExtension_of_lt inputs (referencesBound index member)).symm)
  rw [← agreement] at different
  exact different correct

/-- 字面量的引用至多一个。 -/
theorem WireLiteral.eq_of_mem_references {literal : WireLiteral} {first second : Nat}
    (firstMember : first ∈ literal.references) (secondMember : second ∈ literal.references) :
    first = second := by
  cases literal with
  | constant value => simp [WireLiteral.references] at firstMember
  | wire index negated =>
      simp only [WireLiteral.references, List.mem_singleton] at firstMember secondMember
      rw [firstMember, secondMember]

/-- 首门隔离两个输入时，程序不能计算 `MOD₃`。 -/
theorem not_computes_of_isolated_pair {inputCount : Nat} (program : GeneralProgram inputCount)
    (output : WireLiteral) (residue : Fin 3)
    (atLeastThree : 3 ≤ inputCount)
    (allPaid : ∀ instruction ∈ program.instructions, instruction.paid = true)
    (lengthPositive : 0 < program.instructions.length)
    {position other : Fin inputCount} (different : position ≠ other)
    {leftNegated rightNegated : Bool}
    (firstLeft : (program.instructions.get ⟨0, lengthPositive⟩).left =
      WireLiteral.wire position.val leftNegated)
    (firstRight : (program.instructions.get ⟨0, lengthPositive⟩).right =
      WireLiteral.wire other.val rightNegated)
    (positionIsolated : ∀ i : Fin program.instructions.length, i.val ≠ 0 →
      position.val ∉ (program.instructions.get i).references)
    (otherIsolated : ∀ i : Fin program.instructions.length, i.val ≠ 0 →
      other.val ∉ (program.instructions.get i).references)
    (outputAvoidsPosition : position.val ∉ output.references)
    (outputAvoidsOther : other.val ∉ output.references) :
    ¬ program.Computes output (modThree residue) := by
  intro computes
  obtain ⟨tail, tailNePosition, tailNeOther⟩ :
      ∃ tail : Fin inputCount, tail ≠ position ∧ tail ≠ other := by
    by_contra absent
    push Not at absent
    have subset : (Finset.univ : Finset (Fin inputCount)) ⊆
        ({position, other} : Finset (Fin inputCount)) := by
      intro index _
      by_cases samePosition : index = position
      · simp [samePosition]
      · have sameOther : index = other := absent index samePosition
        simp [sameOther]
    have cardBound := Finset.card_le_card subset
    rw [Finset.card_univ, Fintype.card_fin] at cardBound
    have pairCard : ({position, other} : Finset (Fin inputCount)).card ≤ 2 := by
      have insertBound := Finset.card_insert_le position ({other} : Finset (Fin inputCount))
      simpa using insertBound
    omega
  have positionNeTail : position ≠ tail := Ne.symm tailNePosition
  have otherNeTail : other ≠ tail := Ne.symm tailNeOther
  let first : Fin program.instructions.length := ⟨0, lengthPositive⟩
  have firstPaid : (program.instructions.get first).paid = true :=
    allPaid _ (List.get_mem ..)
  let operation := (program.instructions.get first).operation
  let gateValue : Bool → Bool → Bool := fun a b =>
    operation.evaluate (if leftNegated then !a else a) (if rightNegated then !b else b)
  obtain ⟨a, b, c, d, collision, weightDifferent⟩ :
      ∃ (a b c d : Bool), gateValue a b = gateValue c d ∧
        (if a then 1 else 0) + (if b then 1 else 0) ≠
          (if c then 1 else 0) + (if d then 1 else 0) := by
    by_cases firstSecond : gateValue false false = gateValue false true
    · exact ⟨false, false, false, true, firstSecond, by decide⟩
    · by_cases firstThird : gateValue false false = gateValue true true
      · exact ⟨false, false, true, true, firstThird, by decide⟩
      · have secondThird : gateValue false true = gateValue true true := by
          cases firstValue : gateValue false false <;>
            cases secondValue : gateValue false true <;>
            cases thirdValue : gateValue true true <;> simp_all
        exact ⟨false, true, true, true, secondThird, by decide⟩
  have leftBound : (if a then 1 else 0) + (if b then 1 else 0) < 3 := by
    cases a <;> cases b <;> simp
  have rightBound : (if c then 1 else 0) + (if d then 1 else 0) < 3 := by
    cases c <;> cases d <;> simp
  obtain ⟨bit, separates⟩ := exists_bit_residue_separation leftBound rightBound
    residue.isLt weightDifferent
  let leftInputs := threeStateInputs position other tail a b bit
  let rightInputs := threeStateInputs position other tail c d bit
  have inputsDifferent : modThree residue leftInputs ≠ modThree residue rightInputs := by
    unfold modThree
    rw [inputWeight_threeStateInputs position other tail different positionNeTail otherNeTail a b bit,
      inputWeight_threeStateInputs position other tail different positionNeTail otherNeTail c d bit]
    exact separates
  obtain ⟨leftAssignment, leftAgrees, leftConsistent, leftCorrect⟩ := computes.2 leftInputs
  obtain ⟨rightAssignment, rightAgrees, rightConsistent, rightCorrect⟩ := computes.2 rightInputs
  have inputAgreement : ∀ index, index < inputCount → index ≠ position.val →
      index ≠ other.val → leftAssignment index = rightAssignment index := by
    intro index below notPosition notOther
    rw [leftAgrees ⟨index, below⟩, rightAgrees ⟨index, below⟩]
    exact threeStateInputs_agree_of_ne position other tail a b c d bit
      (fun same => notPosition (congrArg Fin.val same))
      (fun same => notOther (congrArg Fin.val same))
  have leftPosition : leftAssignment position.val = a := by
    rw [leftAgrees position]
    simp [leftInputs, threeStateInputs]
  have leftOther : leftAssignment other.val = b := by
    rw [leftAgrees other]
    simp [leftInputs, threeStateInputs, different.symm]
  have rightPosition : rightAssignment position.val = c := by
    rw [rightAgrees position]
    simp [rightInputs, threeStateInputs]
  have rightOther : rightAssignment other.val = d := by
    rw [rightAgrees other]
    simp [rightInputs, threeStateInputs, different.symm]
  have firstLeftFirst : (program.instructions.get first).left =
      WireLiteral.wire position.val leftNegated := by
    simpa [first] using firstLeft
  have firstRightFirst : (program.instructions.get first).right =
      WireLiteral.wire other.val rightNegated := by
    simpa [first] using firstRight
  have firstAgreement : leftAssignment (inputCount + 0) = rightAssignment (inputCount + 0) := by
    calc leftAssignment (inputCount + 0)
        = (program.instructions.get first).evaluate leftAssignment := by
            simpa [first] using leftConsistent first
      _ = operation.evaluate (if leftNegated then !a else a)
            (if rightNegated then !b else b) := by
            simp only [GeneralInstruction.evaluate]
            rw [firstLeftFirst, firstRightFirst]
            simp [WireLiteral.evaluate, leftPosition, leftOther]
            rfl
      _ = gateValue a b := rfl
      _ = gateValue c d := collision
      _ = operation.evaluate (if leftNegated then !c else c)
            (if rightNegated then !d else d) := rfl
      _ = (program.instructions.get first).evaluate rightAssignment := by
            simp only [GeneralInstruction.evaluate]
            rw [firstLeftFirst, firstRightFirst]
            simp [WireLiteral.evaluate, rightPosition, rightOther]
            rfl
      _ = rightAssignment (inputCount + 0) := by
            simpa [first] using (rightConsistent first).symm
  have wireAgreement : ∀ i : Fin program.instructions.length,
      leftAssignment (inputCount + i.val) = rightAssignment (inputCount + i.val) :=
    wires_agree_of_isolated_first_pair program leftAssignment rightAssignment
      leftConsistent rightConsistent position.val other.val inputAgreement
      (fun i notFirst => ⟨positionIsolated i notFirst, otherIsolated i notFirst⟩)
      firstAgreement
  have outputAgreement : output.evaluate leftAssignment = output.evaluate rightAssignment := by
    cases output with
    | constant value => rfl
    | wire index negated =>
        simp only [WireLiteral.references, List.mem_singleton] at outputAvoidsPosition outputAvoidsOther
        have wireAgree : leftAssignment index = rightAssignment index := by
          by_cases isInput : index < inputCount
          · exact inputAgreement index isInput (Ne.symm outputAvoidsPosition)
              (Ne.symm outputAvoidsOther)
          · have gateInput : inputCount ≤ index := by omega
            have indexBound : index < inputCount + program.instructions.length :=
              computes.1 index (by simp [WireLiteral.references])
            have predecessorBound : index - inputCount < program.instructions.length := by omega
            have same := wireAgreement ⟨index - inputCount, predecessorBound⟩
            have sumEq : inputCount + (index - inputCount) = index := by omega
            rw [sumEq] at same
            exact same
        simp [WireLiteral.evaluate, wireAgree]
  exact inputsDifferent (by
    have leftValue : output.evaluate rightAssignment = modThree residue leftInputs := by
      rw [← outputAgreement]
      exact leftCorrect
    exact leftValue.symm.trans rightCorrect)

/-- 计算 `MOD₃` 的通用二元直线程序至少需要 `2n - 3` 个计费门。 -/
theorem modThree_cost_lower_bound (inputCount : Nat) :
    ∀ (program : GeneralProgram inputCount) (output : WireLiteral) (residue : Fin 3),
      program.Computes output (modThree residue) → 2 * inputCount - 3 ≤ program.cost := by
  induction inputCount using Nat.strong_induction_on with
  | ind inputCount inductionHypothesis =>
      intro program output residue computes
      rcases inputCount with _ | _ | _ | n
      · omega
      · omega
      · -- 两个输入
        by_contra notBound
        have costZero : program.cost = 0 := by omega
        obtain ⟨normalized, normalizedOutput, allPaid, costBound, normalizedComputes⟩ :=
          program.normalize output (modThree residue) computes
        have normalizedCostZero : normalized.cost = 0 := by omega
        have noInstructions : normalized.instructions = [] := by
          unfold GeneralProgram.cost at normalizedCostZero
          rw [List.filter_eq_self.mpr allPaid] at normalizedCostZero
          exact List.eq_nil_of_length_eq_zero normalizedCostZero
        have outputBound : ∀ index ∈ normalizedOutput.references, index < 2 := by
          have bound := normalizedComputes.1
          simpa [noInstructions] using bound
        exact not_computes_of_literal_input (by decide : 2 ≤ 2) normalized normalizedOutput
          residue outputBound normalizedComputes
      · -- 至少三个输入
        have atLeastThree : 3 ≤ Nat.succ (Nat.succ (Nat.succ n)) := by omega
        obtain ⟨normalized, normalizedOutput, allPaid, costBound, normalizedComputes⟩ :=
          program.normalize output (modThree residue) computes
        have lengthPositive : 0 < normalized.instructions.length := by
          by_contra notPositive
          push Not at notPositive
          have empty : normalized.instructions = [] :=
            List.eq_nil_of_length_eq_zero (by omega)
          have outputBound : ∀ index ∈ normalizedOutput.references,
              index < Nat.succ (Nat.succ (Nat.succ n)) := by
            have bound := normalizedComputes.1
            simpa [empty] using bound
          exact not_computes_of_literal_input (by omega) normalized normalizedOutput residue
            outputBound normalizedComputes
        let first : Fin normalized.instructions.length := ⟨0, lengthPositive⟩
        have firstPaid : (normalized.instructions.get first).paid = true :=
          allPaid _ (List.get_mem ..)
        obtain ⟨positionValue, otherValue, leftNegated, rightNegated, valuesDifferent,
          firstLeft, firstRight⟩ := exists_distinct_wire_sources_of_paid firstPaid
        have firstLeftFirst : (normalized.instructions.get first).left =
            WireLiteral.wire positionValue leftNegated := by
          simpa [first] using firstLeft
        have firstRightFirst : (normalized.instructions.get first).right =
            WireLiteral.wire otherValue rightNegated := by
          simpa [first] using firstRight
        have firstValue : first.val = 0 := rfl
        have firstReads : positionValue ∈ (normalized.instructions.get first).references := by
          show positionValue ∈ ((normalized.instructions.get first).left.references ++
            (normalized.instructions.get first).right.references)
          rw [firstLeftFirst]
          exact List.mem_append.mpr (Or.inl (by simp [WireLiteral.references]))
        have otherReads : otherValue ∈ (normalized.instructions.get first).references := by
          show otherValue ∈ ((normalized.instructions.get first).left.references ++
            (normalized.instructions.get first).right.references)
          rw [firstRightFirst]
          exact List.mem_append.mpr (Or.inr (by simp [WireLiteral.references]))
        have positionValueBound : positionValue < Nat.succ (Nat.succ (Nat.succ n)) := by
          have bound := normalized.wellFormed first positionValue firstReads
          omega
        have otherValueBound : otherValue < Nat.succ (Nat.succ (Nat.succ n)) := by
          have bound := normalized.wellFormed first otherValue otherReads
          omega
        let position : Fin (Nat.succ (Nat.succ (Nat.succ n))) :=
          ⟨positionValue, positionValueBound⟩
        let other : Fin (Nat.succ (Nat.succ (Nat.succ n))) :=
          ⟨otherValue, otherValueBound⟩
        have positionVal : position.val = positionValue := rfl
        have otherVal : other.val = otherValue := rfl
        have positionDifferent : position ≠ other := by
          intro same
          exact valuesDifferent (congrArg Fin.val same)
        have oneLePosition : 1 ≤ normalized.paidReadCount positionValue := by
          have member : (normalized.instructions.get first) ∈
              normalized.instructions.filter (fun instruction =>
                instruction.paid && decide (positionValue ∈ instruction.references)) :=
            List.mem_filter.mpr ⟨List.get_mem .., by
              rw [Bool.and_eq_true]
              exact ⟨firstPaid, by rw [decide_eq_true_eq]; exact firstReads⟩⟩
          unfold GeneralProgram.paidReadCount
          exact List.length_pos_of_mem member
        by_cases largePosition : 2 ≤ normalized.paidReadCount positionValue
        · -- 固定 `position` 输入
          have largePosition' : 2 ≤ normalized.paidReadCount position.val := by
            rw [positionVal]
            exact largePosition
          have restrictedComputes := computes_restrictAt normalized position residue
            normalizedOutput normalizedComputes
          have restrictedBound := inductionHypothesis (Nat.succ (Nat.succ n)) (by omega)
            (normalized.restrictAt position false)
            (normalizedOutput.restrictAt position.val false) residue restrictedComputes
          rw [GeneralProgram.cost_restrictAt_eq] at restrictedBound
          have paidLeCost : normalized.paidReadCount position.val ≤ normalized.cost :=
            GeneralProgram.paidReadCount_le_cost normalized position.val
          have costIdentity : normalized.cost =
              (normalized.cost - normalized.paidReadCount position.val) +
                normalized.paidReadCount position.val :=
            (Nat.sub_add_cancel paidLeCost).symm
          have normalizedBound : 2 * Nat.succ (Nat.succ (Nat.succ n)) - 3 ≤ normalized.cost := by
            omega
          omega
        · have positionCount : normalized.paidReadCount positionValue = 1 := by omega
          have oneLeOther : 1 ≤ normalized.paidReadCount otherValue := by
            have member : (normalized.instructions.get first) ∈
                normalized.instructions.filter (fun instruction =>
                  instruction.paid && decide (otherValue ∈ instruction.references)) :=
              List.mem_filter.mpr ⟨List.get_mem .., by
                rw [Bool.and_eq_true]
                exact ⟨firstPaid, by rw [decide_eq_true_eq]; exact otherReads⟩⟩
            unfold GeneralProgram.paidReadCount
            exact List.length_pos_of_mem member
          by_cases largeOther : 2 ≤ normalized.paidReadCount otherValue
          · -- 固定 `other` 输入
            have largeOther' : 2 ≤ normalized.paidReadCount other.val := by
              rw [otherVal]
              exact largeOther
            have restrictedComputes := computes_restrictAt normalized other residue
              normalizedOutput normalizedComputes
            have restrictedBound := inductionHypothesis (Nat.succ (Nat.succ n)) (by omega)
              (normalized.restrictAt other false)
              (normalizedOutput.restrictAt other.val false) residue restrictedComputes
            rw [GeneralProgram.cost_restrictAt_eq] at restrictedBound
            have paidLeCost : normalized.paidReadCount other.val ≤ normalized.cost :=
              GeneralProgram.paidReadCount_le_cost normalized other.val
            have costIdentity : normalized.cost =
                (normalized.cost - normalized.paidReadCount other.val) +
                  normalized.paidReadCount other.val :=
              (Nat.sub_add_cancel paidLeCost).symm
            have normalizedBound : 2 * Nat.succ (Nat.succ (Nat.succ n)) - 3 ≤ normalized.cost := by
              omega
            omega
          · -- 两个输入都只被首门读取，三态碰撞
            have otherCount : normalized.paidReadCount otherValue = 1 := by omega
            have positionIsolated : ∀ i : Fin normalized.instructions.length, i.val ≠ 0 →
                positionValue ∉ (normalized.instructions.get i).references := by
              intro i notFirst reads
              have same := GeneralProgram.reads_only_first_of_paidReadCount normalized
                positionValue allPaid positionCount firstReads reads
              exact notFirst (by simpa using congrArg Fin.val same)
            have otherIsolated : ∀ i : Fin normalized.instructions.length, i.val ≠ 0 →
                otherValue ∉ (normalized.instructions.get i).references := by
              intro i notFirst reads
              have same := GeneralProgram.reads_only_first_of_paidReadCount normalized
                otherValue allPaid otherCount otherReads reads
              exact notFirst (by simpa using congrArg Fin.val same)
            by_cases outputReadsPosition : positionValue ∈ normalizedOutput.references
            · exfalso
              have outputBoundInputs : ∀ index ∈ normalizedOutput.references,
                  index < Nat.succ (Nat.succ (Nat.succ n)) := by
                intro index member
                have same := WireLiteral.eq_of_mem_references member outputReadsPosition
                subst same
                exact positionValueBound
              exact not_computes_of_literal_input (by omega) normalized normalizedOutput residue
                outputBoundInputs normalizedComputes
            · by_cases outputReadsOther : otherValue ∈ normalizedOutput.references
              · exfalso
                have outputBoundInputs : ∀ index ∈ normalizedOutput.references,
                    index < Nat.succ (Nat.succ (Nat.succ n)) := by
                  intro index member
                  have same := WireLiteral.eq_of_mem_references member outputReadsOther
                  subst same
                  exact otherValueBound
                exact not_computes_of_literal_input (by omega) normalized normalizedOutput residue
                  outputBoundInputs normalizedComputes
              · exfalso
                exact not_computes_of_isolated_pair normalized normalizedOutput residue
                    atLeastThree allPaid lengthPositive positionDifferent firstLeft firstRight
                    positionIsolated otherIsolated outputReadsPosition outputReadsOther
                    normalizedComputes

end DeltaCircuit.BooleanComplexity
