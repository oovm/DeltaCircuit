/-
# MOD₃ 门消除：输入限制的语义底座

门消除归纳需要固定一个输入变量，并统计被删去的门数。经典论证把
“一元门”视为免费：固定输入后，读取该输入的门退化为一元函数，可以
并入下游门的操作。

由于布尔二元基本身包含全部二元函数，极性与取反都可以吸收到门的
操作里，不需要额外门。因此本文件使用带极性字面量：

* `Literal`：常量，或某根线取反/不取反；
* `GeneralProgram`：每条指令读取两个字面量，线编号沿用
  `inputCount + 门下标` 的约定；
* `cost`：两个源都是不同线的引用时，这条指令才计一门；
* `restrictAt`：固定一个输入为常量，其余线编号前移。

随后证明：

1. 限制后程序仍是合法程序，且门数只减不增；
2. 限制后的赋值可以延拓回原程序，保持所有门方程。

这些是门消除归纳的局部构件：归纳步固定一个变量后至少删去两门，
最终得到 `MOD₃` 的 `2n - 3` 下界。
-/
import DeltaCircuitBooleanComplexity.BooleanProgram
import DeltaCircuitBooleanComplexity.Mod3
import Mathlib.Data.Fin.SuccPred
import Mathlib.Algebra.BigOperators.Fin

namespace DeltaCircuit.BooleanComplexity

/-- 若 `g` 成立蕴含 `f` 成立，则按 `g` 过滤后的长度不超过按 `f` 过滤后的长度。 -/
theorem length_filter_le_of_imp {α : Type*} :
    ∀ (list : List α) (f g : α → Bool),
      (∀ element ∈ list, g element = true → f element = true) →
      (list.filter g).length ≤ (list.filter f).length
  | [], _, _, _ => by simp
  | head :: tail, f, g, implication => by
      have headImplication : g head = true → f head = true :=
        implication head (List.mem_cons_self ..)
      have tailImplication : ∀ element ∈ tail, g element = true → f element = true :=
        fun element elementMember => implication element (List.mem_cons_of_mem _ elementMember)
      have tailBound := length_filter_le_of_imp tail f g tailImplication
      cases headG : g head <;> cases headF : f head
      · simpa [headG, headF] using tailBound
      · simp [headG, headF]
        omega
      · exact absurd (headImplication headG) (by simp [headF])
      · simp [headG, headF]
        omega

/-- 带极性字面量：常量，或某根线取反/不取反。 -/
inductive Literal where
  | constant (value : Bool)
  | wire (index : Nat) (negated : Bool)

namespace Literal

/-- 字面量引用的线编号；常量不引用任何线。 -/
def references : Literal → List Nat
  | .constant _ => []
  | .wire index _ => [index]

/-- 在完整线赋值下计算字面量。 -/
def evaluate (literal : Literal) (assignment : Nat → Bool) : Bool :=
  match literal with
  | .constant value => value
  | .wire index negated =>
      if negated then !(assignment index) else assignment index

/-- 固定第 `position` 根输入线为 `value`，并把线编号前移一格。 -/
def restrictAt (position : Nat) (value : Bool) : Literal → Literal
  | .constant constantValue => .constant constantValue
  | .wire index negated =>
      if index = position then .constant (if negated then !value else value)
      else if index < position then .wire index negated
      else .wire (index - 1) negated

/-- 限制后的引用要么来自原来的同一位置，要么来自后移一格的位置。 -/
theorem mem_references_restrictAt {position : Nat} {value : Bool} {literal : Literal}
    {source : Nat} (member : source ∈ (literal.restrictAt position value).references) :
    (source ∈ literal.references ∧ source < position) ∨
      (source + 1 ∈ literal.references ∧ position < source + 1) := by
  cases literal with
  | constant constantValue =>
      simp [Literal.restrictAt, Literal.references] at member
  | wire index negated =>
      simp only [Literal.restrictAt] at member
      by_cases same : index = position
      · rw [if_pos same] at member
        simp [Literal.references] at member
      · rw [if_neg same] at member
        by_cases below : index < position
        · rw [if_pos below] at member
          have sourceEq : source = index := by simpa [Literal.references] using member
          exact Or.inl ⟨by simp [Literal.references, sourceEq], by omega⟩
        · rw [if_neg below] at member
          have sourceEq : source + 1 = index := by
            have raw : source = index - 1 := by
              simpa [Literal.references] using member
            omega
          exact Or.inr ⟨by simpa [Literal.references, sourceEq], by omega⟩

end Literal

/-- 通用指令：两个带极性字面量与一个二元操作。 -/
structure GeneralInstruction where
  operation : BinaryBooleanOperation
  left : Literal
  right : Literal

namespace GeneralInstruction

/-- 指令引用的线编号。 -/
def references (instruction : GeneralInstruction) : List Nat :=
  instruction.left.references ++ instruction.right.references

/-- 在完整线赋值下计算指令输出。 -/
def evaluate (instruction : GeneralInstruction) (assignment : Nat → Bool) : Bool :=
  instruction.operation.evaluate (instruction.left.evaluate assignment)
    (instruction.right.evaluate assignment)

/-- 两个源都是不同线的引用时，这条指令才计一门。 -/
def paid (instruction : GeneralInstruction) : Bool :=
  match instruction.left, instruction.right with
  | .wire leftIndex _, .wire rightIndex _ => decide (leftIndex ≠ rightIndex)
  | _, _ => false

/-- 对指令的两个字面量同时做输入限制。 -/
def restrictAt (position : Nat) (value : Bool) (instruction : GeneralInstruction) :
    GeneralInstruction where
  operation := instruction.operation
  left := instruction.left.restrictAt position value
  right := instruction.right.restrictAt position value

theorem mem_references_restrictAt {position : Nat} {value : Bool}
    {instruction : GeneralInstruction} {source : Nat}
    (member : source ∈ (instruction.restrictAt position value).references) :
    (source ∈ instruction.references ∧ source < position) ∨
      (source + 1 ∈ instruction.references ∧ position < source + 1) := by
  simp only [GeneralInstruction.references, GeneralInstruction.restrictAt] at member ⊢
  simp only [List.mem_append] at member ⊢
  rcases member with leftMember | rightMember
  · obtain (⟨oldMember, below⟩ | ⟨oldMember, above⟩) :=
      Literal.mem_references_restrictAt leftMember
    · exact Or.inl ⟨Or.inl oldMember, below⟩
    · exact Or.inr ⟨Or.inl oldMember, above⟩
  · obtain (⟨oldMember, below⟩ | ⟨oldMember, above⟩) :=
      Literal.mem_references_restrictAt rightMember
    · exact Or.inl ⟨Or.inr oldMember, below⟩
    · exact Or.inr ⟨Or.inr oldMember, above⟩

/-- 限制只会把计费门变成免费门。 -/
theorem paid_restrictAt {position : Nat} {value : Bool}
    (instruction : GeneralInstruction)
    (paidRestricted : (instruction.restrictAt position value).paid = true) :
    instruction.paid = true := by
  cases leftShape : instruction.left with
  | constant constantValue =>
      have restrictedPaid : (instruction.restrictAt position value).paid = false := by
        simp [GeneralInstruction.paid, GeneralInstruction.restrictAt, Literal.restrictAt,
          leftShape]
      rw [restrictedPaid] at paidRestricted
      exact absurd paidRestricted (by simp)
  | wire leftIndex leftNegated =>
      cases rightShape : instruction.right with
      | constant constantValue =>
          have restrictedPaid : (instruction.restrictAt position value).paid = false := by
            simp [GeneralInstruction.paid, GeneralInstruction.restrictAt, Literal.restrictAt,
              leftShape, rightShape]
          rw [restrictedPaid] at paidRestricted
          exact absurd paidRestricted (by simp)
      | wire rightIndex rightNegated =>
          by_cases sameIndex : leftIndex = rightIndex
          · subst sameIndex
            have restrictedPaid : (instruction.restrictAt position value).paid = false := by
              simp only [GeneralInstruction.paid, GeneralInstruction.restrictAt, leftShape,
                rightShape, Literal.restrictAt]
              by_cases sameWire : leftIndex = position
              · simp [sameWire]
              · by_cases below : leftIndex < position
                · simp [sameWire, below]
                · simp [sameWire, below]
            rw [restrictedPaid] at paidRestricted
            exact absurd paidRestricted (by simp)
          · have distinct : leftIndex ≠ rightIndex := sameIndex
            simp [GeneralInstruction.paid, leftShape, rightShape, distinct]

end GeneralInstruction

/-- 通用二元直线程序；第 `i` 条指令的输出线为 `inputCount + i`。 -/
structure GeneralProgram (inputCount : Nat) where
  instructions : List GeneralInstruction
  wellFormed : ∀ (i : Fin instructions.length) (source : Nat),
    source ∈ (instructions.get i).references → source < inputCount + i.val

namespace GeneralProgram

variable {inputCount : Nat}

/-- 程序赋值与所有门方程一致。 -/
def Consistent (program : GeneralProgram inputCount) (assignment : Nat → Bool) : Prop :=
  ∀ i : Fin program.instructions.length,
    assignment (inputCount + i.val) =
      (program.instructions.get i).evaluate assignment

/-- 计费门数：两个源都是不同线的引用才计一门。 -/
def cost (program : GeneralProgram inputCount) : Nat :=
  (program.instructions.filter (fun instruction => instruction.paid)).length

/-- 读取某根线的指令数。 -/
def referenceCount (program : GeneralProgram inputCount) (wire : Nat) : Nat :=
  (Finset.univ.filter fun i : Fin program.instructions.length =>
    wire ∈ (program.instructions.get i).references).card

/-- 固定第 `position` 个输入为 `value`，得到少一个输入的程序。 -/
def restrictAt (program : GeneralProgram (inputCount + 1))
    (position : Fin (inputCount + 1)) (value : Bool) : GeneralProgram inputCount where
  instructions := program.instructions.map (
    GeneralInstruction.restrictAt position.val value)
  wellFormed := by
    intro index source member
    have indexValid : index.val < program.instructions.length := by
      have := index.isLt
      simpa using this
    let originalIndex : Fin program.instructions.length := ⟨index.val, indexValid⟩
    have getEquality : (program.instructions.map
        (GeneralInstruction.restrictAt position.val value)).get index =
        (program.instructions.get originalIndex).restrictAt position.val value := by
      simp [List.get_eq_getElem, List.getElem_map, originalIndex]
    rw [getEquality] at member
    obtain (⟨oldMember, below⟩ | ⟨oldMember, above⟩) :=
      GeneralInstruction.mem_references_restrictAt member
    · have oldBound := program.wellFormed originalIndex source oldMember
      have positionBound := position.isLt
      have originalValue : originalIndex.val = index.val := rfl
      omega
    · have oldBound := program.wellFormed originalIndex (source + 1) oldMember
      have positionBound := position.isLt
      have originalValue : originalIndex.val = index.val := rfl
      omega

/-- 映射中的计费指令来自一条原计费指令。 -/
theorem exists_paid_of_mem_map (program : GeneralProgram (inputCount + 1))
    {position : Fin (inputCount + 1)} {value : Bool}
    {instruction : GeneralInstruction}
    (member : instruction ∈ program.instructions.map
      (GeneralInstruction.restrictAt position.val value))
    (paidRestricted : instruction.paid = true) :
    ∃ original ∈ program.instructions,
      GeneralInstruction.paid original = true ∧
        instruction = GeneralInstruction.restrictAt position.val value original := by
  obtain ⟨original, originalMember, equality⟩ := List.mem_map.mp member
  subst equality
  exact ⟨original, originalMember,
    GeneralInstruction.paid_restrictAt original paidRestricted, rfl⟩

/-- 限制不会增加计费门数。 -/
theorem cost_restrictAt_le (program : GeneralProgram (inputCount + 1))
    (position : Fin (inputCount + 1)) (value : Bool) :
    (program.restrictAt position value).cost ≤ program.cost := by
  unfold GeneralProgram.cost
  have mapped : (program.restrictAt position value).instructions =
      program.instructions.map (GeneralInstruction.restrictAt position.val value) := rfl
  rw [mapped, List.filter_map, List.length_map]
  apply length_filter_le_of_imp
  intro instruction member paidRestricted
  exact GeneralInstruction.paid_restrictAt instruction paidRestricted

end GeneralProgram

/-- 删去第 `position` 根输入线后，原赋值在新线号上的读取方式。 -/
def restrictAssignment {inputCount : Nat} (position : Fin (inputCount + 1))
    (assignment : Nat → Bool) : Nat → Bool :=
  fun index => assignment (if index < position.val then index else index + 1)

/-- 输入线前移一格后，原线号对应的新线号。 -/
def shiftWire (position : Nat) (wire : Nat) : Nat :=
  if wire < position then wire else wire - 1

theorem restrictAssignment_of_lt {inputCount : Nat} (position : Fin (inputCount + 1))
    (assignment : Nat → Bool) {index : Nat} (below : index < position.val) :
    restrictAssignment position assignment index = assignment index := by
  simp [restrictAssignment, below]

theorem restrictAssignment_of_gt {inputCount : Nat} (position : Fin (inputCount + 1))
    (assignment : Nat → Bool) {index : Nat} (above : position.val < index) :
    restrictAssignment position assignment (index - 1) = assignment index := by
  have notBelow : ¬ index - 1 < position.val := by omega
  simp only [restrictAssignment, notBelow, if_false]
  rw [Nat.sub_add_cancel (by omega : 1 ≤ index)]

theorem restrictAssignment_shiftWire {inputCount : Nat} (position : Fin (inputCount + 1))
    (assignment : Nat → Bool) (wire : Nat) (different : wire ≠ position.val) :
    restrictAssignment position assignment (shiftWire position.val wire) = assignment wire := by
  by_cases below : wire < position.val
  · have shifted : shiftWire position.val wire = wire := by simp [shiftWire, below]
    rw [shifted, restrictAssignment_of_lt position assignment below]
  · have above : position.val < wire := by omega
    have shifted : shiftWire position.val wire = wire - 1 := by simp [shiftWire, below]
    rw [shifted, restrictAssignment_of_gt position assignment above]

namespace Literal

/-- 限制后的字面量在压缩赋值下与原字面量取值一致。 -/
theorem evaluate_restrictAssignment {inputCount : Nat} (position : Fin (inputCount + 1))
    (value : Bool) (assignment : Nat → Bool) (positionValue : assignment position.val = value)
    (literal : Literal) :
    (literal.restrictAt position.val value).evaluate (restrictAssignment position assignment) =
      literal.evaluate assignment := by
  cases literal with
  | constant constantValue => rfl
  | wire index negated =>
      by_cases same : index = position.val
      · subst same
        simp [Literal.restrictAt, Literal.evaluate, positionValue]
      · by_cases below : index < position.val
        · simp only [Literal.restrictAt, if_neg same, if_pos below, Literal.evaluate]
          rw [restrictAssignment_of_lt position assignment below]
        · simp only [Literal.restrictAt, if_neg same, if_neg below, Literal.evaluate]
          rw [restrictAssignment_of_gt position assignment (by omega : position.val < index)]

end Literal

namespace GeneralInstruction

/-- 限制后的指令在压缩赋值下与原指令取值一致。 -/
theorem evaluate_restrictAssignment {inputCount : Nat} (position : Fin (inputCount + 1))
    (value : Bool) (assignment : Nat → Bool) (positionValue : assignment position.val = value)
    (instruction : GeneralInstruction) :
    (instruction.restrictAt position.val value).evaluate
        (restrictAssignment position assignment) = instruction.evaluate assignment := by
  obtain ⟨operation, left, right⟩ := instruction
  simp only [GeneralInstruction.evaluate, GeneralInstruction.restrictAt]
  rw [Literal.evaluate_restrictAssignment position value assignment positionValue left,
    Literal.evaluate_restrictAssignment position value assignment positionValue right]

end GeneralInstruction

namespace GeneralProgram

/-- 原程序的一致赋值可以压缩成限制后程序的一致赋值。 -/
theorem consistent_restrictAt {inputCount : Nat} (program : GeneralProgram (inputCount + 1))
    (position : Fin (inputCount + 1)) (value : Bool) (assignment : Nat → Bool)
    (consistent : program.Consistent assignment) (positionValue : assignment position.val = value) :
    (program.restrictAt position value).Consistent (restrictAssignment position assignment) := by
  simp only [GeneralProgram.restrictAt, GeneralProgram.Consistent]
  intro index
  have indexValid : index.val < program.instructions.length := by
    simpa using index.isLt
  let originalIndex : Fin program.instructions.length := ⟨index.val, indexValid⟩
  have getEquality : (program.instructions.map (GeneralInstruction.restrictAt position.val value)).get index =
      (program.instructions.get originalIndex).restrictAt position.val value := by
    simp [List.get_eq_getElem, List.getElem_map, originalIndex]
  rw [getEquality]
  have lineEquality : restrictAssignment position assignment (inputCount + index.val) =
      assignment (inputCount + 1 + index.val) := by
    have notBelow : ¬ inputCount + index.val < position.val := by
      have bound := position.isLt
      omega
    simp only [restrictAssignment, notBelow, if_false]
    congr 1
    omega
  rw [lineEquality]
  have originalConsistent : assignment (inputCount + 1 + index.val) =
      (program.instructions.get originalIndex).evaluate assignment := by
    simpa using consistent originalIndex
  rw [originalConsistent]
  exact (GeneralInstruction.evaluate_restrictAssignment position value assignment positionValue
    (program.instructions.get originalIndex)).symm

end GeneralProgram

/-- 程序在输出线 `output` 上实现目标函数。 -/
def GeneralProgram.Computes {inputCount : Nat} (program : GeneralProgram inputCount)
    (output : Nat) (target : (Fin inputCount → Bool) → Bool) : Prop :=
  ∀ inputs : Fin inputCount → Bool, ∃ assignment : Nat → Bool,
    (∀ i : Fin inputCount, assignment i.val = inputs i) ∧
    program.Consistent assignment ∧
    assignment output = target inputs

/-- 在第 `position` 位插入一个输入比特后的重量。 -/
theorem inputWeight_insertNth {inputCount : Nat} (position : Fin (inputCount + 1))
    (value : Bool) (restricted : Fin inputCount → Bool) :
    inputWeight (Fin.insertNth position value restricted) =
      (if value then 1 else 0) + inputWeight restricted := by
  unfold inputWeight
  have split := Fin.sum_univ_succAbove
    (fun index : Fin (inputCount + 1) =>
      if Fin.insertNth (α := fun _ => Bool) position value restricted index then 1 else 0) position
  simpa [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using split

/-- 插入 `false` 不改变 MOD₃ 的剩余类判定。 -/
theorem modThree_insertNth_false {inputCount : Nat} (position : Fin (inputCount + 1))
    (residue : Fin 3) (restricted : Fin inputCount → Bool) :
    modThree residue (Fin.insertNth position false restricted) = modThree residue restricted := by
  unfold modThree
  rw [inputWeight_insertNth]
  simp

/-- 固定一个输入为 `false`，程序在压缩后的输入上仍实现同一个 MOD₃ 判定。 -/
theorem computes_restrictAt {inputCount : Nat} (program : GeneralProgram (inputCount + 1))
    (position : Fin (inputCount + 1)) (residue : Fin 3) (output : Nat)
    (outputDifferent : output ≠ position.val)
    (computes : program.Computes output (modThree residue)) :
    (program.restrictAt position false).Computes (shiftWire position.val output) (modThree residue) := by
  intro restrictedInputs
  let originalInputs : Fin (inputCount + 1) → Bool :=
    Fin.insertNth position false restrictedInputs
  obtain ⟨assignment, agrees, consistent, correct⟩ := computes originalInputs
  have positionValue : assignment position.val = false := by
    simpa [originalInputs] using agrees position
  refine ⟨restrictAssignment position assignment, ?_, ?_, ?_⟩
  · intro index
    have succValue : restrictAssignment position assignment index.val =
        assignment (position.succAbove index).val := by
      by_cases below : index.val < position.val
      · have castBelow : Fin.castSucc index < position := below
        rw [restrictAssignment_of_lt position assignment below,
          Fin.succAbove_of_castSucc_lt position index castBelow]
        rfl
      · have notCastBelow : ¬ Fin.castSucc index < position := below
        unfold Fin.succAbove
        rw [if_neg notCastBelow]
        simp [restrictAssignment, below]
    rw [succValue, agrees (position.succAbove index)]
    simp [originalInputs]
  · exact program.consistent_restrictAt position false assignment consistent positionValue
  · rw [restrictAssignment_shiftWire position assignment output outputDifferent, correct]
    simpa only [originalInputs] using modThree_insertNth_false position residue restrictedInputs

end DeltaCircuit.BooleanComplexity
