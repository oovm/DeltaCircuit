/-
# MOD₃ 门消除：输入限制的语义底座

门消除归纳需要固定一个输入变量，并统计被删去的门数。经典论证把
“一元门”视为免费：固定输入后，读取该输入的门退化为一元函数，可以
并入下游门的操作。

由于布尔二元基本身包含全部二元函数，极性与取反都可以吸收到门的
操作里，不需要额外门。因此本文件使用带极性字面量：

* `WireLiteral`：常量，或某根线取反/不取反；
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
inductive WireLiteral where
  | constant (value : Bool)
  | wire (index : Nat) (negated : Bool)

namespace WireLiteral

/-- 字面量引用的线编号；常量不引用任何线。 -/
def references : WireLiteral → List Nat
  | .constant _ => []
  | .wire index _ => [index]

/-- 在完整线赋值下计算字面量。 -/
def evaluate (literal : WireLiteral) (assignment : Nat → Bool) : Bool :=
  match literal with
  | .constant value => value
  | .wire index negated =>
      if negated then !(assignment index) else assignment index

/-- 固定第 `position` 根输入线为 `value`，并把线编号前移一格。 -/
def restrictAt (position : Nat) (value : Bool) : WireLiteral → WireLiteral
  | .constant constantValue => .constant constantValue
  | .wire index negated =>
      if index = position then .constant (if negated then !value else value)
      else if index < position then .wire index negated
      else .wire (index - 1) negated

/-- 限制后的引用要么来自原来的同一位置，要么来自后移一格的位置。 -/
theorem mem_references_restrictAt {position : Nat} {value : Bool} {literal : WireLiteral}
    {source : Nat} (member : source ∈ (literal.restrictAt position value).references) :
    (source ∈ literal.references ∧ source < position) ∨
      (source + 1 ∈ literal.references ∧ position < source + 1) := by
  cases literal with
  | constant constantValue =>
      simp [WireLiteral.restrictAt, WireLiteral.references] at member
  | wire index negated =>
      simp only [WireLiteral.restrictAt] at member
      by_cases same : index = position
      · rw [if_pos same] at member
        simp [WireLiteral.references] at member
      · rw [if_neg same] at member
        by_cases below : index < position
        · rw [if_pos below] at member
          have sourceEq : source = index := by simpa [WireLiteral.references] using member
          exact Or.inl ⟨by simp [WireLiteral.references, sourceEq], by omega⟩
        · rw [if_neg below] at member
          have sourceEq : source + 1 = index := by
            have raw : source = index - 1 := by
              simpa [WireLiteral.references] using member
            omega
          exact Or.inr ⟨by simpa [WireLiteral.references, sourceEq], by omega⟩

end WireLiteral

/-- 通用指令：两个带极性字面量与一个二元操作。 -/
structure GeneralInstruction where
  operation : BinaryBooleanOperation
  left : WireLiteral
  right : WireLiteral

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
      WireLiteral.mem_references_restrictAt leftMember
    · exact Or.inl ⟨Or.inl oldMember, below⟩
    · exact Or.inr ⟨Or.inl oldMember, above⟩
  · obtain (⟨oldMember, below⟩ | ⟨oldMember, above⟩) :=
      WireLiteral.mem_references_restrictAt rightMember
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
        simp [GeneralInstruction.paid, GeneralInstruction.restrictAt, WireLiteral.restrictAt,
          leftShape]
      rw [restrictedPaid] at paidRestricted
      exact absurd paidRestricted (by simp)
  | wire leftIndex leftNegated =>
      cases rightShape : instruction.right with
      | constant constantValue =>
          have restrictedPaid : (instruction.restrictAt position value).paid = false := by
            simp [GeneralInstruction.paid, GeneralInstruction.restrictAt, WireLiteral.restrictAt,
              leftShape, rightShape]
          rw [restrictedPaid] at paidRestricted
          exact absurd paidRestricted (by simp)
      | wire rightIndex rightNegated =>
          by_cases sameIndex : leftIndex = rightIndex
          · subst sameIndex
            have restrictedPaid : (instruction.restrictAt position value).paid = false := by
              simp only [GeneralInstruction.paid, GeneralInstruction.restrictAt, leftShape,
                rightShape, WireLiteral.restrictAt]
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

namespace WireLiteral

/-- 限制后的字面量在压缩赋值下与原字面量取值一致。 -/
theorem evaluate_restrictAssignment {inputCount : Nat} (position : Fin (inputCount + 1))
    (value : Bool) (assignment : Nat → Bool) (positionValue : assignment position.val = value)
    (literal : WireLiteral) :
    (literal.restrictAt position.val value).evaluate (restrictAssignment position assignment) =
      literal.evaluate assignment := by
  cases literal with
  | constant constantValue => rfl
  | wire index negated =>
      by_cases same : index = position.val
      · subst same
        simp [WireLiteral.restrictAt, WireLiteral.evaluate, positionValue]
      · by_cases below : index < position.val
        · simp only [WireLiteral.restrictAt, if_neg same, if_pos below, WireLiteral.evaluate]
          rw [restrictAssignment_of_lt position assignment below]
        · simp only [WireLiteral.restrictAt, if_neg same, if_neg below, WireLiteral.evaluate]
          rw [restrictAssignment_of_gt position assignment (by omega : position.val < index)]

end WireLiteral

namespace GeneralInstruction

/-- 限制后的指令在压缩赋值下与原指令取值一致。 -/
theorem evaluate_restrictAssignment {inputCount : Nat} (position : Fin (inputCount + 1))
    (value : Bool) (assignment : Nat → Bool) (positionValue : assignment position.val = value)
    (instruction : GeneralInstruction) :
    (instruction.restrictAt position.val value).evaluate
        (restrictAssignment position assignment) = instruction.evaluate assignment := by
  obtain ⟨operation, left, right⟩ := instruction
  simp only [GeneralInstruction.evaluate, GeneralInstruction.restrictAt]
  rw [WireLiteral.evaluate_restrictAssignment position value assignment positionValue left,
    WireLiteral.evaluate_restrictAssignment position value assignment positionValue right]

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

/-- 程序在输出字面量上实现目标函数；输出字面量的引用必须都是合法线号。 -/
def GeneralProgram.Computes {inputCount : Nat} (program : GeneralProgram inputCount)
    (output : WireLiteral) (target : (Fin inputCount → Bool) → Bool) : Prop :=
  (∀ index ∈ output.references, index < inputCount + program.instructions.length) ∧
  ∀ inputs : Fin inputCount → Bool, ∃ assignment : Nat → Bool,
    (∀ i : Fin inputCount, assignment i.val = inputs i) ∧
    program.Consistent assignment ∧
    output.evaluate assignment = target inputs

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
    (position : Fin (inputCount + 1)) (residue : Fin 3) (output : WireLiteral)
    (computes : program.Computes output (modThree residue)) :
    (program.restrictAt position false).Computes
      (output.restrictAt position.val false) (modThree residue) := by
  refine ⟨?_, ?_⟩
  · intro source member
    have lengthEq : (program.restrictAt position false).instructions.length =
        program.instructions.length := by
      simp [GeneralProgram.restrictAt]
    rw [lengthEq]
    obtain (⟨oldMember, below⟩ | ⟨oldMember, above⟩) :=
      WireLiteral.mem_references_restrictAt member
    · have oldBound := computes.1 source oldMember
      have positionBound := position.isLt
      omega
    · have oldBound := computes.1 (source + 1) oldMember
      have positionBound := position.isLt
      omega
  · intro restrictedInputs
    let originalInputs : Fin (inputCount + 1) → Bool :=
      Fin.insertNth position false restrictedInputs
    obtain ⟨assignment, agrees, consistent, correct⟩ := computes.2 originalInputs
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
    · rw [WireLiteral.evaluate_restrictAssignment position false assignment positionValue output, correct]
      simpa only [originalInputs] using modThree_insertNth_false position residue restrictedInputs

namespace WireLiteral

/-- 字面量取反。 -/
def negate : WireLiteral → WireLiteral
  | .constant value => .constant (!value)
  | .wire index negated => .wire index (!negated)

/-- 把字面量中引用的第 0 根线替换为另一个字面量；其余线保持不变。 -/
def substitute (literal base : WireLiteral) : WireLiteral :=
  match literal with
  | .constant value => .constant value
  | .wire 0 negated => if negated then base.negate else base
  | .wire index negated => .wire index negated

/-- 固定位置之外的线引用在限制后只做编号前移。 -/
theorem restrictAt_wire_of_ne (index position : Nat) (negated value : Bool)
    (different : index ≠ position) :
    (WireLiteral.wire index negated).restrictAt position value =
      if index < position then .wire index negated else .wire (index - 1) negated := by
  simp [WireLiteral.restrictAt, different]

/-- 取反字面量的求值等于求值后取反。 -/
theorem evaluate_negate (literal : WireLiteral) (assignment : Nat → Bool) :
    (literal.negate).evaluate assignment = !literal.evaluate assignment := by
  cases literal with
  | constant value => cases value <;> simp [WireLiteral.negate, WireLiteral.evaluate]
  | wire index negated =>
      cases negated
      · cases assignment index <;> simp [WireLiteral.negate, WireLiteral.evaluate]
      · cases assignment index <;> simp [WireLiteral.negate, WireLiteral.evaluate]

/-- 替换后的求值等于把第 0 根线换成基字面量取值后的求值。 -/
theorem evaluate_substitute (literal base : WireLiteral) (assignment : Nat → Bool) :
    (literal.substitute base).evaluate assignment =
      literal.evaluate (fun index =>
        if index = 0 then base.evaluate assignment else assignment index) := by
  cases literal with
  | constant value => rfl
  | wire index negated =>
      by_cases zero : index = 0
      · subst zero
        cases negated
        · simp only [WireLiteral.substitute]
          simp [WireLiteral.evaluate]
        · simp only [WireLiteral.substitute, if_true]
          rw [WireLiteral.evaluate_negate]
          simp [WireLiteral.evaluate]
      · simp [WireLiteral.substitute, zero, WireLiteral.evaluate]

/-- 只引用第 0 根线的字面量，取值只依赖赋值在第 0 根线的值。 -/
theorem evaluate_congr_zero {literal : WireLiteral} {left right : Nat → Bool}
    (zeroEqual : left 0 = right 0)
    (references : ∀ index ∈ literal.references, index = 0) :
    literal.evaluate left = literal.evaluate right := by
  cases literal with
  | constant value => rfl
  | wire index negated =>
      have indexZero : index = 0 := references index (by simp [WireLiteral.references])
      subst indexZero
      simp [WireLiteral.evaluate, zeroEqual]

/-- 取反不改变引用集合。 -/
theorem references_negate (literal : WireLiteral) :
    literal.negate.references = literal.references := by
  cases literal <;> simp [WireLiteral.negate, WireLiteral.references]

/-- 替换后的引用来自原字面量的非零线，或来自替代字面量。 -/
theorem references_substitute {literal base : WireLiteral} {index : Nat}
    (member : index ∈ (literal.substitute base).references) :
    (index ∈ literal.references ∧ index ≠ 0) ∨ index ∈ base.references := by
  cases literal with
  | constant value => simp [WireLiteral.substitute, WireLiteral.references] at member
  | wire wireIndex negated =>
      by_cases zero : wireIndex = 0
      · subst zero
        cases negated
        · have reduced : (WireLiteral.wire 0 false).substitute base = base := rfl
          rw [reduced] at member
          exact Or.inr member
        · have reduced : (WireLiteral.wire 0 true).substitute base = base.negate := rfl
          rw [reduced, WireLiteral.references_negate] at member
          exact Or.inr member
      · simp [WireLiteral.substitute, zero, WireLiteral.references] at member ⊢
        exact Or.inl ⟨by simpa using member, by omega⟩

/-- 任意一元布尔函数都等于某个只引用第 0 根线的字面量。 -/
theorem exists_literal_of_unary (f : Bool → Bool) :
    ∃ template : WireLiteral, (∀ index ∈ template.references, index = 0) ∧
      ∀ value, f value = template.evaluate (fun _ => value) := by
  cases falseValue : f false with
  | false =>
      cases trueValue : f true with
      | false =>
          exact ⟨.constant false, by simp [WireLiteral.references],
            by intro value; cases value <;> simp [falseValue, trueValue, WireLiteral.evaluate]⟩
      | true =>
          exact ⟨.wire 0 false, by simp [WireLiteral.references],
            by intro value; cases value <;> simp [falseValue, trueValue, WireLiteral.evaluate]⟩
  | true =>
      cases trueValue : f true with
      | false =>
          exact ⟨.wire 0 true, by simp [WireLiteral.references],
            by intro value; cases value <;> simp [falseValue, trueValue, WireLiteral.evaluate]⟩
      | true =>
          exact ⟨.constant true, by simp [WireLiteral.references],
            by intro value; cases value <;> simp [falseValue, trueValue, WireLiteral.evaluate]⟩

/-- 把第 `position` 根线替换为给定字面量，其余线编号前移。 -/
def substituteWire (literal : WireLiteral) (position : Nat) (replacement : WireLiteral) : WireLiteral :=
  match literal with
  | .constant value => .constant value
  | .wire index negated =>
      if index = position then if negated then replacement.negate else replacement
      else if index < position then .wire index negated
      else .wire (index - 1) negated

/-- 线替换后的引用来自原引用（按位置分段）或来自替代字面量。 -/
theorem mem_references_substituteWire {literal : WireLiteral} {position : Nat} {replacement : WireLiteral}
    {source : Nat} (member : source ∈ (literal.substituteWire position replacement).references) :
    (source ∈ literal.references ∧ source < position) ∨
      (source + 1 ∈ literal.references ∧ position < source + 1) ∨
      (source ∈ replacement.references ∧ position ∈ literal.references) := by
  cases literal with
  | constant value =>
      simp [WireLiteral.substituteWire, WireLiteral.references] at member
  | wire index negated =>
      by_cases same : index = position
      · subst same
        cases negated
        · have reduced : (WireLiteral.wire index false).substituteWire index replacement =
            replacement := by simp [WireLiteral.substituteWire]
          rw [reduced] at member
          exact Or.inr (Or.inr ⟨member, by simp [WireLiteral.references]⟩)
        · have reduced : (WireLiteral.wire index true).substituteWire index replacement =
            replacement.negate := by simp [WireLiteral.substituteWire]
          rw [reduced] at member
          rw [WireLiteral.references_negate] at member
          exact Or.inr (Or.inr ⟨member, by simp [WireLiteral.references]⟩)
      · simp only [WireLiteral.substituteWire, if_neg same] at member
        by_cases below : index < position
        · simp only [if_pos below] at member
          have sourceEq : source = index := by simpa [WireLiteral.references] using member
          exact Or.inl ⟨by simpa [WireLiteral.references, sourceEq], by omega⟩
        · simp only [if_neg below] at member
          have sourceEq : source + 1 = index := by
            have raw : source = index - 1 := by simpa [WireLiteral.references] using member
            omega
          exact Or.inr (Or.inl ⟨by simpa [WireLiteral.references, sourceEq], by omega⟩)

/-- 赋值在字面量引用的线上取值一致，则字面量取值一致。 -/
theorem evaluate_congr {literal : WireLiteral} (left right : Nat → Bool)
    (agree : ∀ index ∈ literal.references, left index = right index) :
    literal.evaluate left = literal.evaluate right := by
  cases literal with
  | constant value => rfl
  | wire index negated =>
      simp [WireLiteral.evaluate, agree index (by simp [WireLiteral.references])]

/-- 线替换在压缩赋值下保持字面量取值。 -/
theorem evaluate_substituteWire {literal : WireLiteral} (position : Nat) (replacement : WireLiteral)
    (original compressed : Nat → Bool)
    (compress : ∀ index, compressed index =
        if index < position then original index else original (index + 1))
    (wireValue : original position = replacement.evaluate original)
    (replacementBound : ∀ index ∈ replacement.references, index < position) :
    (literal.substituteWire position replacement).evaluate compressed =
      literal.evaluate original := by
  cases literal with
  | constant value => rfl
  | wire index negated =>
      by_cases same : index = position
      · subst same
        cases negated
        · have reduced : (WireLiteral.wire index false).substituteWire index replacement =
            replacement := by simp [WireLiteral.substituteWire]
          have rhs : (WireLiteral.wire index false).evaluate original = original index := rfl
          rw [reduced, rhs]
          exact (WireLiteral.evaluate_congr (literal := replacement) (left := compressed)
            (right := original)
            (fun source member => by
              rw [compress, if_pos (replacementBound source member)])).trans wireValue.symm
        · have reduced : (WireLiteral.wire index true).substituteWire index replacement =
            replacement.negate := by simp [WireLiteral.substituteWire]
          have rhs : (WireLiteral.wire index true).evaluate original = !(original index) := rfl
          rw [reduced, rhs, WireLiteral.evaluate_negate]
          refine congrArg Bool.not ?_
          exact (WireLiteral.evaluate_congr (literal := replacement) (left := compressed)
            (right := original)
            (fun source member => by
              rw [compress, if_pos (replacementBound source member)])).trans wireValue.symm
      · simp only [WireLiteral.substituteWire, if_neg same]
        by_cases below : index < position
        · simp only [if_pos below, WireLiteral.evaluate]
          rw [compress index, if_pos below]
        · simp only [if_neg below, WireLiteral.evaluate]
          rw [compress (index - 1), if_neg (by omega : ¬ index - 1 < position)]
          have : 1 ≤ index := by omega
          rw [Nat.sub_add_cancel this]

/-- 线引用字面量的线编号；常量返回 0。 -/
def wireIndex : WireLiteral → Nat
  | .constant _ => 0
  | .wire index _ => index

/-- 字面量是否为线引用。 -/
def isWire : WireLiteral → Bool
  | .constant _ => false
  | .wire _ _ => true

theorem wireIndex_negate (literal : WireLiteral) :
    literal.negate.wireIndex = literal.wireIndex := by
  cases literal <;> simp [WireLiteral.negate, WireLiteral.wireIndex]

/-- 替换结果的线编号只依赖原线编号，不依赖极性。 -/
theorem wireIndex_substituteWire (index position : Nat) (replacement : WireLiteral) :
    ∀ leftNegated rightNegated : Bool,
      ((WireLiteral.wire index leftNegated).substituteWire position replacement).wireIndex =
        ((WireLiteral.wire index rightNegated).substituteWire position replacement).wireIndex := by
  intro leftNegated rightNegated
  by_cases atPosition : index = position
  · subst atPosition
    cases leftNegated <;> cases rightNegated <;>
      simp [WireLiteral.substituteWire, WireLiteral.wireIndex_negate]
  · by_cases below : index < position
    · simp [WireLiteral.substituteWire, atPosition, below, WireLiteral.wireIndex]
    · simp [WireLiteral.substituteWire, atPosition, below, WireLiteral.wireIndex]

end WireLiteral

namespace GeneralInstruction

/-- 免费指令的输出恒等于某个字面量，且该字面量只引用指令自身的输入线。 -/
theorem exists_literal_of_unpaid (instruction : GeneralInstruction)
    (unpaid : instruction.paid = false) :
    ∃ literal : WireLiteral, (∀ index ∈ literal.references, index ∈ instruction.references) ∧
      ∀ assignment, instruction.evaluate assignment = literal.evaluate assignment := by
  obtain ⟨operation, left, right⟩ := instruction
  cases left with
  | constant constantLeft =>
      cases right with
      | constant constantRight =>
          exact ⟨.constant (operation.evaluate constantLeft constantRight),
            by simp [GeneralInstruction.references, WireLiteral.references],
            by intro assignment; rfl⟩
      | wire index negated =>
          obtain ⟨template, templateReferences, templateCorrect⟩ :=
            WireLiteral.exists_literal_of_unary (fun value =>
              operation.evaluate constantLeft (if negated then !value else value))
          refine ⟨template.substitute (.wire index false), ?_, ?_⟩
          · intro source member
            rcases WireLiteral.references_substitute member with ⟨oldMember, nonzero⟩ | wireMember
            · have zeroValue : source = 0 := templateReferences source oldMember
              omega
            · simp [GeneralInstruction.references, WireLiteral.references] at wireMember ⊢
              exact wireMember
          · intro assignment
            show operation.evaluate constantLeft
              (WireLiteral.evaluate (.wire index negated) assignment) = _
            have substituteValue :
                (template.substitute (.wire index false)).evaluate assignment =
                  template.evaluate (fun _ => assignment index) := by
              rw [WireLiteral.evaluate_substitute]
              exact WireLiteral.evaluate_congr_zero (by simp [WireLiteral.evaluate]) templateReferences
            rw [substituteValue, ← templateCorrect]
            simp [WireLiteral.evaluate]
  | wire index leftNegated =>
      cases right with
      | constant constantRight =>
          obtain ⟨template, templateReferences, templateCorrect⟩ :=
            WireLiteral.exists_literal_of_unary (fun value =>
              operation.evaluate (if leftNegated then !value else value) constantRight)
          refine ⟨template.substitute (.wire index false), ?_, ?_⟩
          · intro source member
            rcases WireLiteral.references_substitute member with ⟨oldMember, nonzero⟩ | wireMember
            · have zeroValue : source = 0 := templateReferences source oldMember
              omega
            · simp [GeneralInstruction.references, WireLiteral.references] at wireMember ⊢
              exact wireMember
          · intro assignment
            show operation.evaluate (WireLiteral.evaluate (.wire index leftNegated) assignment)
              constantRight = _
            have substituteValue :
                (template.substitute (.wire index false)).evaluate assignment =
                  template.evaluate (fun _ => assignment index) := by
              rw [WireLiteral.evaluate_substitute]
              exact WireLiteral.evaluate_congr_zero (by simp [WireLiteral.evaluate]) templateReferences
            rw [substituteValue, ← templateCorrect]
            simp [WireLiteral.evaluate]
      | wire rightIndex rightNegated =>
          have sameIndex : index = rightIndex := by
            simp [GeneralInstruction.paid, decide_eq_true_eq] at unpaid
            exact unpaid
          subst sameIndex
          obtain ⟨template, templateReferences, templateCorrect⟩ :=
            WireLiteral.exists_literal_of_unary (fun value =>
              operation.evaluate (if leftNegated then !value else value)
                (if rightNegated then !value else value))
          refine ⟨template.substitute (.wire index false), ?_, ?_⟩
          · intro source member
            rcases WireLiteral.references_substitute member with ⟨oldMember, nonzero⟩ | wireMember
            · have zeroValue : source = 0 := templateReferences source oldMember
              omega
            · simp [GeneralInstruction.references, WireLiteral.references] at wireMember ⊢
              exact wireMember
          · intro assignment
            show operation.evaluate (WireLiteral.evaluate (.wire index leftNegated) assignment)
              (WireLiteral.evaluate (.wire index rightNegated) assignment) = _
            have substituteValue :
                (template.substitute (.wire index false)).evaluate assignment =
                  template.evaluate (fun _ => assignment index) := by
              rw [WireLiteral.evaluate_substitute]
              exact WireLiteral.evaluate_congr_zero (by simp [WireLiteral.evaluate]) templateReferences
            rw [substituteValue, ← templateCorrect]
            simp [WireLiteral.evaluate]

/-- 计费且未读取被固定位置的指令，限制后仍计费。 -/
theorem paid_restrictAt_of_references_excluding (instruction : GeneralInstruction)
    (position : Nat) (value : Bool) (paid : instruction.paid = true)
    (excluding : position ∉ instruction.references) :
    (instruction.restrictAt position value).paid = true := by
  obtain ⟨operation, left, right⟩ := instruction
  cases left with
  | constant constantLeft =>
      simp [GeneralInstruction.paid] at paid
  | wire leftIndex leftNegated =>
      cases right with
      | constant constantRight =>
          simp [GeneralInstruction.paid] at paid
      | wire rightIndex rightNegated =>
          simp only [GeneralInstruction.paid] at paid
          have distinct : leftIndex ≠ rightIndex := by simpa using paid
          simp [GeneralInstruction.references, WireLiteral.references, List.mem_append,
            List.mem_singleton] at excluding
          have leftExcluding : leftIndex ≠ position := fun same => excluding.1 same.symm
          have rightExcluding : rightIndex ≠ position := fun same => excluding.2 same.symm
          simp only [GeneralInstruction.restrictAt,
            WireLiteral.restrictAt_wire_of_ne leftIndex position leftNegated value leftExcluding,
            WireLiteral.restrictAt_wire_of_ne rightIndex position rightNegated value rightExcluding,
            GeneralInstruction.paid]
          by_cases leftBelow : leftIndex < position
          · by_cases rightBelow : rightIndex < position
            · simp only [if_pos leftBelow, if_pos rightBelow, decide_eq_true_eq]
              exact distinct
            · simp only [if_pos leftBelow, if_neg rightBelow, decide_eq_true_eq]
              omega
          · by_cases rightBelow : rightIndex < position
            · simp only [if_neg leftBelow, if_pos rightBelow, decide_eq_true_eq]
              omega
            · simp only [if_neg leftBelow, if_neg rightBelow, decide_eq_true_eq]
              omega

/-- 读取被固定位置的指令，限制后必为免费门。 -/
theorem not_paid_restrictAt_of_references (instruction : GeneralInstruction)
    (position : Nat) (value : Bool) (reading : position ∈ instruction.references) :
    (instruction.restrictAt position value).paid = false := by
  obtain ⟨operation, left, right⟩ := instruction
  cases left with
  | constant constantLeft =>
      simp [GeneralInstruction.paid, GeneralInstruction.restrictAt, WireLiteral.restrictAt]
  | wire leftIndex leftNegated =>
      cases right with
      | constant constantRight =>
          simp [GeneralInstruction.paid, GeneralInstruction.restrictAt, WireLiteral.restrictAt]
      | wire rightIndex rightNegated =>
          simp only [GeneralInstruction.references, WireLiteral.references, List.mem_append,
            List.mem_singleton] at reading
          obtain leftSame | rightSame := reading
          · simp [GeneralInstruction.restrictAt, WireLiteral.restrictAt, leftSame,
              GeneralInstruction.paid]
          · simp [GeneralInstruction.restrictAt, WireLiteral.restrictAt, rightSame,
              GeneralInstruction.paid]

/-- 计费当且仅当两个字面量都是线引用且线编号不同。 -/
theorem paid_iff (instruction : GeneralInstruction) :
    instruction.paid = (instruction.left.isWire && instruction.right.isWire &&
      decide (instruction.left.wireIndex ≠ instruction.right.wireIndex)) := by
  cases instruction with
  | mk operation left right =>
      cases left with
      | constant constantLeft =>
          cases right <;> simp [GeneralInstruction.paid, WireLiteral.isWire, WireLiteral.wireIndex]
      | wire leftIndex leftNegated =>
          cases right with
          | constant constantRight =>
              simp [GeneralInstruction.paid, WireLiteral.isWire, WireLiteral.wireIndex]
          | wire rightIndex rightNegated =>
              show decide (leftIndex ≠ rightIndex) =
                (true && true && decide (leftIndex ≠ rightIndex))
              simp

/-- 对指令的两个字面量同时做线替换。 -/
def substituteWire (instruction : GeneralInstruction) (position : Nat) (replacement : WireLiteral) :
    GeneralInstruction :=
  { operation := instruction.operation
    left := instruction.left.substituteWire position replacement
    right := instruction.right.substituteWire position replacement }

/-- 线替换后的引用。 -/
theorem mem_references_substituteWire {instruction : GeneralInstruction} {position : Nat}
    {replacement : WireLiteral} {source : Nat}
    (member : source ∈ (instruction.substituteWire position replacement).references) :
    (source ∈ instruction.references ∧ source < position) ∨
      (source + 1 ∈ instruction.references ∧ position < source + 1) ∨
      (source ∈ replacement.references ∧ position ∈ instruction.references) := by
  simp only [GeneralInstruction.references, GeneralInstruction.substituteWire,
    List.mem_append] at member ⊢
  rcases member with leftMember | rightMember
  · rcases WireLiteral.mem_references_substituteWire leftMember with
      ⟨oldMember, below⟩ | ⟨oldMember, above⟩ | ⟨oldMember, reading⟩
    · exact Or.inl ⟨Or.inl oldMember, below⟩
    · exact Or.inr (Or.inl ⟨Or.inl oldMember, above⟩)
    · exact Or.inr (Or.inr ⟨oldMember, Or.inl reading⟩)
  · rcases WireLiteral.mem_references_substituteWire rightMember with
      ⟨oldMember, below⟩ | ⟨oldMember, above⟩ | ⟨oldMember, reading⟩
    · exact Or.inl ⟨Or.inr oldMember, below⟩
    · exact Or.inr (Or.inl ⟨Or.inr oldMember, above⟩)
    · exact Or.inr (Or.inr ⟨oldMember, Or.inr reading⟩)

/-- 线替换不会把免费门变成计费门。 -/
theorem paid_substituteWire {instruction : GeneralInstruction} {position : Nat}
    {replacement : WireLiteral}
    (paidRestricted : (instruction.substituteWire position replacement).paid = true) :
    instruction.paid = true := by
  rw [GeneralInstruction.paid_iff] at paidRestricted ⊢
  simp only [Bool.and_eq_true, and_assoc] at paidRestricted ⊢
  obtain ⟨leftIsWire, rightIsWire, indexDistinct⟩ := paidRestricted
  obtain ⟨operation, left, right⟩ := instruction
  cases left with
  | constant constantLeft =>
      simp [GeneralInstruction.substituteWire, WireLiteral.substituteWire, WireLiteral.isWire]
        at leftIsWire
  | wire leftIndex leftNegated =>
      cases right with
      | constant constantRight =>
          simp [GeneralInstruction.substituteWire, WireLiteral.substituteWire, WireLiteral.isWire]
            at rightIsWire
      | wire rightIndex rightNegated =>
          unfold GeneralInstruction.substituteWire at indexDistinct
          simp only [GeneralInstruction.left, GeneralInstruction.right] at indexDistinct
          refine ⟨?_, ?_, ?_⟩
          · simp [WireLiteral.isWire]
          · simp [WireLiteral.isWire]
          · rw [decide_eq_true_eq]
            by_cases same : leftIndex = rightIndex
            · subst same
              have merge :
                  ((WireLiteral.wire leftIndex leftNegated).substituteWire position
                    replacement).wireIndex =
                    ((WireLiteral.wire leftIndex rightNegated).substituteWire position
                      replacement).wireIndex :=
                WireLiteral.wireIndex_substituteWire leftIndex position replacement leftNegated
                  rightNegated
              rw [merge] at indexDistinct
              simp at indexDistinct
            · exact same

/-- 线替换在压缩赋值下保持指令取值。 -/
theorem evaluate_substituteWire {instruction : GeneralInstruction} {position : Nat}
    {replacement : WireLiteral} (original compressed : Nat → Bool)
    (compress : ∀ index, compressed index =
        if index < position then original index else original (index + 1))
    (wireValue : original position = replacement.evaluate original)
    (replacementBound : ∀ index ∈ replacement.references, index < position) :
    (instruction.substituteWire position replacement).evaluate compressed =
      instruction.evaluate original := by
  obtain ⟨operation, left, right⟩ := instruction
  show operation.evaluate
      ((left.substituteWire position replacement).evaluate compressed)
      ((right.substituteWire position replacement).evaluate compressed) = _
  rw [WireLiteral.evaluate_substituteWire (literal := left) position replacement original compressed
      compress wireValue replacementBound,
    WireLiteral.evaluate_substituteWire (literal := right) position replacement original compressed
      compress wireValue replacementBound]
  rfl

/-- 赋值在指令引用的线上取值一致，则指令取值一致。 -/
theorem evaluate_congr {instruction : GeneralInstruction} (left right : Nat → Bool)
    (agree : ∀ index ∈ instruction.references, left index = right index) :
    instruction.evaluate left = instruction.evaluate right := by
  obtain ⟨operation, literalLeft, literalRight⟩ := instruction
  show operation.evaluate (literalLeft.evaluate left) (literalRight.evaluate left) =
    operation.evaluate (literalLeft.evaluate right) (literalRight.evaluate right)
  simp only [GeneralInstruction.references] at agree
  rw [WireLiteral.evaluate_congr (literal := literalLeft) (left := left) (right := right)
      (fun source member => agree source (List.mem_append.mpr (Or.inl member))),
    WireLiteral.evaluate_congr (literal := literalRight) (left := left) (right := right)
      (fun source member => agree source (List.mem_append.mpr (Or.inr member)))]

end GeneralInstruction

/-- 列表按 `p ∧ ¬q` 过滤的长度等于按 `p` 过滤减去按 `p ∧ q` 过滤。 -/
theorem length_filter_and_not (list : List α) (p q : α → Bool) :
    (list.filter fun element => p element && !q element).length =
      (list.filter p).length - (list.filter fun element => p element && q element).length := by
  induction list with
  | nil => simp
  | cons head tail inductionHypothesis =>
      have tailBound : (tail.filter fun element => p element && q element).length ≤
          (tail.filter p).length :=
        length_filter_le_of_imp tail p (fun element => p element && q element)
          fun element _ andProof => by
            rw [Bool.and_eq_true] at andProof
            exact andProof.1
      cases hq : q head <;> cases hp : p head <;>
        simp [hp, hq, inductionHypothesis] <;> omega

namespace GeneralProgram

/-- 读取线 `position` 的计费指令数。 -/
def paidReadCount (program : GeneralProgram inputCount) (position : Nat) : Nat :=
  (program.instructions.filter fun instruction =>
    instruction.paid && decide (position ∈ instruction.references)).length

/-- 限制后的代价等于原代价减去读取被固定位置的计费指令数。 -/
theorem cost_restrictAt_eq (program : GeneralProgram (inputCount + 1))
    (position : Fin (inputCount + 1)) (value : Bool) :
    (program.restrictAt position value).cost =
      program.cost - program.paidReadCount position.val := by
  unfold GeneralProgram.cost GeneralProgram.paidReadCount
  have mapped : (program.restrictAt position value).instructions =
      program.instructions.map (GeneralInstruction.restrictAt position.val value) := rfl
  rw [mapped]
  have predicate : ((fun instruction => instruction.paid) ∘
      GeneralInstruction.restrictAt position.val value) =
      (fun instruction : GeneralInstruction =>
        instruction.paid && decide (position.val ∉ instruction.references)) := by
    funext instruction
    simp only [Function.comp_apply]
    by_cases reading : position.val ∈ instruction.references
    · rw [GeneralInstruction.not_paid_restrictAt_of_references instruction position.val value
        reading]
      simp [reading]
    · have membership : decide (position.val ∉ instruction.references) = true := by
        simp [reading]
      rw [membership]
      by_cases paid : instruction.paid = true
      · rw [GeneralInstruction.paid_restrictAt_of_references_excluding instruction position.val
          value paid reading]
        simp [paid]
      · have restrictedUnpaid :
            (instruction.restrictAt position.val value).paid = false := by
          by_cases restrictedPaid : (instruction.restrictAt position.val value).paid = true
          · exact absurd (GeneralInstruction.paid_restrictAt instruction restrictedPaid) paid
          · simpa using restrictedPaid
        simp [restrictedUnpaid, paid]
  simp only [List.filter_map, List.length_map]
  rw [predicate]
  simp only [decide_not]
  exact length_filter_and_not program.instructions (fun instruction => instruction.paid)
    (fun instruction => decide (position.val ∈ instruction.references))

end GeneralProgram

/-- 删去第 `position` 根线后，原赋值在新线号上的读取方式。 -/
def wireCompress (position : Nat) (assignment : Nat → Bool) : Nat → Bool :=
  fun index => if index < position then assignment index else assignment (index + 1)

theorem wireCompress_apply (position : Nat) (assignment : Nat → Bool) (index : Nat) :
    wireCompress position assignment index =
      if index < position then assignment index else assignment (index + 1) := rfl

namespace GeneralProgram

variable {inputCount : Nat}

/-- 删去第 `gateIndex` 条指令的输出线，用给定字面量替代其引用；后续线编号前移。 -/
def eliminateGate (program : GeneralProgram inputCount) (gateIndex : Nat) (replacement : WireLiteral)
    (replacementBound : ∀ index ∈ replacement.references, index < inputCount + gateIndex) :
    GeneralProgram inputCount where
  instructions := program.instructions.take gateIndex ++
    (program.instructions.drop (gateIndex + 1)).map
      (fun (instruction : GeneralInstruction) =>
        instruction.substituteWire (inputCount + gateIndex) replacement)
  wellFormed := by
    intro index source member
    have takeLength : (program.instructions.take gateIndex).length =
        min gateIndex program.instructions.length := by rw [List.length_take]
    have dropLength : (program.instructions.drop (gateIndex + 1)).length =
        program.instructions.length - (gateIndex + 1) := by
      rw [List.length_drop]
    have lengthFacts : index.val < (program.instructions.take gateIndex).length +
        (program.instructions.drop (gateIndex + 1)).length := by
      have bounded := index.isLt
      have total : (program.instructions.take gateIndex ++
          (program.instructions.drop (gateIndex + 1)).map
            (fun (instruction : GeneralInstruction) =>
              instruction.substituteWire (inputCount + gateIndex) replacement)).length =
          (program.instructions.take gateIndex).length +
            (program.instructions.drop (gateIndex + 1)).length := by
        rw [List.length_append, List.length_map]
      omega
    by_cases below : index.val < (program.instructions.take gateIndex).length
    · have getPart : (program.instructions.take gateIndex ++
          (program.instructions.drop (gateIndex + 1)).map
            (fun (instruction : GeneralInstruction) =>
              instruction.substituteWire (inputCount + gateIndex) replacement)).get index =
          program.instructions.get ⟨index.val, by omega⟩ := by
        grind
      rw [getPart] at member
      have oldBound := program.wellFormed ⟨index.val, by omega⟩ source member
      omega
    · have takeLe : (program.instructions.take gateIndex).length ≤ index.val := by omega
      have getPart : (program.instructions.take gateIndex ++
          (program.instructions.drop (gateIndex + 1)).map
            (fun (instruction : GeneralInstruction) =>
              instruction.substituteWire (inputCount + gateIndex) replacement)).get index =
          (program.instructions.get ⟨index.val - (program.instructions.take gateIndex).length +
            (gateIndex + 1), by
              simp only [takeLength, dropLength]
              omega⟩).substituteWire (inputCount + gateIndex) replacement := by
        grind
      rw [getPart] at member
      obtain (⟨oldMember, oldBelow⟩ | ⟨oldMember, oldAbove⟩ | ⟨oldMember, reading⟩) :=
        GeneralInstruction.mem_references_substituteWire member
      · have oldBound := program.wellFormed
          ⟨index.val - (program.instructions.take gateIndex).length + (gateIndex + 1), by omega⟩
          source oldMember
        simp only [takeLength] at oldBound ⊢
        omega
      · have oldBound := program.wellFormed
          ⟨index.val - (program.instructions.take gateIndex).length + (gateIndex + 1), by omega⟩
          (source + 1) oldMember
        simp only [takeLength] at oldBound ⊢
        omega
      · have bound := replacementBound source oldMember
        omega

/-- 线删除不会增加计费门数。 -/
theorem cost_eliminateGate_le (program : GeneralProgram inputCount) (gateIndex : Nat)
    (replacement : WireLiteral)
    (replacementBound : ∀ index ∈ replacement.references, index < inputCount + gateIndex) :
    (program.eliminateGate gateIndex replacement replacementBound).cost ≤ program.cost := by
  unfold GeneralProgram.cost GeneralProgram.eliminateGate
  have dropBound :
      (((program.instructions.drop (gateIndex + 1)).map
          (fun (instruction : GeneralInstruction) =>
            instruction.substituteWire (inputCount + gateIndex) replacement)).filter
        (fun instruction => instruction.paid)).length ≤
      ((program.instructions.drop (gateIndex + 1)).filter
        (fun instruction => instruction.paid)).length := by
    rw [List.filter_map, List.length_map]
    apply length_filter_le_of_imp
    intro instruction member paidRestricted
    exact GeneralInstruction.paid_substituteWire paidRestricted
  have dropTail : program.instructions.drop (gateIndex + 1) =
      (program.instructions.drop gateIndex).tail := by
    rcases Nat.lt_or_ge gateIndex program.instructions.length with lt | ge
    · have : (program.instructions.drop gateIndex).tail =
          (program.instructions[gateIndex] ::
            program.instructions.drop (gateIndex + 1)).tail := by
        rw [← List.cons_getElem_drop_succ]
      rw [this, List.tail_cons]
    · have first : program.instructions.drop gateIndex = [] :=
        List.drop_eq_nil_of_le (by omega)
      have second : program.instructions.drop (gateIndex + 1) = [] :=
        List.drop_eq_nil_of_le (by omega)
      rw [first, second, List.tail_nil]
  have tailBound : ((program.instructions.drop (gateIndex + 1)).filter
      (fun instruction => instruction.paid)).length ≤
      ((program.instructions.drop gateIndex).filter
        (fun instruction => instruction.paid)).length := by
    rw [dropTail]
    cases dropped : program.instructions.drop gateIndex with
    | nil => simp
    | cons head tail =>
        rw [List.tail_cons]
        by_cases hp : (fun instruction => instruction.paid) head
        · rw [List.filter_cons_of_pos hp]
          simp [List.length_cons]
        · rw [List.filter_cons_of_neg hp]
  calc ((program.instructions.take gateIndex ++
          (program.instructions.drop (gateIndex + 1)).map
            (fun (instruction : GeneralInstruction) =>
              instruction.substituteWire (inputCount + gateIndex) replacement)).filter
        (fun instruction => instruction.paid)).length
    _ = ((program.instructions.take gateIndex).filter
          (fun instruction => instruction.paid)).length +
        (((program.instructions.drop (gateIndex + 1)).map
            (fun (instruction : GeneralInstruction) =>
              instruction.substituteWire (inputCount + gateIndex) replacement)).filter
          (fun instruction => instruction.paid)).length := by
        rw [List.filter_append, List.length_append]
    _ ≤ ((program.instructions.take gateIndex).filter
          (fun instruction => instruction.paid)).length +
        ((program.instructions.drop (gateIndex + 1)).filter
          (fun instruction => instruction.paid)).length := Nat.add_le_add_left dropBound _
    _ ≤ ((program.instructions.take gateIndex).filter
          (fun instruction => instruction.paid)).length +
        ((program.instructions.drop gateIndex).filter
          (fun instruction => instruction.paid)).length := Nat.add_le_add_left tailBound _
    _ = ((program.instructions.take gateIndex ++
          program.instructions.drop gateIndex).filter
          (fun instruction => instruction.paid)).length := by
        rw [List.filter_append, List.length_append]
    _ = (program.instructions.filter (fun instruction => instruction.paid)).length := by
        rw [List.take_append_drop]

/-- 原程序的一致赋值在压缩线号后仍与删门后的程序一致。 -/
theorem consistent_eliminateGate (program : GeneralProgram inputCount) {gateIndex : Nat}
    (gateIndexBound : gateIndex < program.instructions.length)
    (replacement : WireLiteral)
    (replacementBound : ∀ index ∈ replacement.references, index < inputCount + gateIndex)
    (assignment : Nat → Bool) (consistent : program.Consistent assignment)
    (wireValue : assignment (inputCount + gateIndex) = replacement.evaluate assignment) :
    (program.eliminateGate gateIndex replacement replacementBound).Consistent
      (wireCompress (inputCount + gateIndex) assignment) := by
  simp only [GeneralProgram.eliminateGate, GeneralProgram.Consistent]
  intro index
  have takeLength : (program.instructions.take gateIndex).length = gateIndex := by
    rw [List.length_take]; omega
  have lengthLe : (program.instructions.take gateIndex ++
      (program.instructions.drop (gateIndex + 1)).map
        (fun (instruction : GeneralInstruction) =>
          instruction.substituteWire (inputCount + gateIndex) replacement)).length ≤
      program.instructions.length - 1 := by
    rw [List.length_append, List.length_map, List.length_take, List.length_drop]
    omega
  have indexValid : index.val < program.instructions.length := by
    have bounded := index.isLt
    omega
  have successorValid : index.val + 1 < program.instructions.length := by
    have bounded := index.isLt
    omega
  by_cases below : index.val < gateIndex
  · have getTake : (program.instructions.take gateIndex ++
        (program.instructions.drop (gateIndex + 1)).map
          (fun (instruction : GeneralInstruction) =>
            instruction.substituteWire (inputCount + gateIndex) replacement)).get index =
        program.instructions.get ⟨index.val, indexValid⟩ := by
      grind
    rw [getTake]
    have compressWire :
        wireCompress (inputCount + gateIndex) assignment (inputCount + index.val) =
          assignment (inputCount + index.val) := by
      rw [wireCompress_apply, if_pos (by omega :
        inputCount + index.val < inputCount + gateIndex)]
    rw [compressWire, consistent ⟨index.val, indexValid⟩]
    exact GeneralInstruction.evaluate_congr (left := assignment)
      (right := wireCompress (inputCount + gateIndex) assignment)
      (fun source member => by
        have sourceBound : source < inputCount + index.val := by
          simpa using program.wellFormed ⟨index.val, indexValid⟩ source member
        rw [wireCompress_apply, if_pos (by omega : source < inputCount + gateIndex)])
  · have getDrop : (program.instructions.take gateIndex ++
        (program.instructions.drop (gateIndex + 1)).map
          (fun (instruction : GeneralInstruction) =>
            instruction.substituteWire (inputCount + gateIndex) replacement)).get index =
        (program.instructions.get ⟨index.val + 1, successorValid⟩).substituteWire
          (inputCount + gateIndex) replacement := by
      grind
    rw [getDrop]
    have compressWire :
        wireCompress (inputCount + gateIndex) assignment (inputCount + index.val) =
          assignment (inputCount + index.val + 1) := by
      rw [wireCompress_apply, if_neg (by omega :
        ¬ inputCount + index.val < inputCount + gateIndex)]
    rw [compressWire]
    have originalConsistent : assignment (inputCount + index.val + 1) =
        (program.instructions.get ⟨index.val + 1, successorValid⟩).evaluate assignment := by
      convert consistent ⟨index.val + 1, successorValid⟩ using 1
    rw [originalConsistent]
    exact (GeneralInstruction.evaluate_substituteWire
        (instruction := program.instructions.get ⟨index.val + 1, successorValid⟩)
        (position := inputCount + gateIndex) (original := assignment)
        (compressed := wireCompress (inputCount + gateIndex) assignment)
        (wireCompress_apply (inputCount + gateIndex) assignment) wireValue replacementBound).symm

/-- 删去一个免费门并保持输出字面量语义。 -/
theorem computes_eliminateGate (program : GeneralProgram inputCount) {gateIndex : Nat}
    (gateIndexBound : gateIndex < program.instructions.length)
    (replacement : WireLiteral)
    (replacementBound : ∀ index ∈ replacement.references, index < inputCount + gateIndex)
    (output : WireLiteral) {target : (Fin inputCount → Bool) → Bool}
    (computes : program.Computes output target)
    (wireValue : ∀ assignment, program.Consistent assignment →
        assignment (inputCount + gateIndex) = replacement.evaluate assignment) :
    (program.eliminateGate gateIndex replacement replacementBound).Computes
      (output.substituteWire (inputCount + gateIndex) replacement) target := by
  refine ⟨?_, ?_⟩
  · intro source member
    have lengthEq : (program.eliminateGate gateIndex replacement replacementBound).instructions.length =
        gateIndex + (program.instructions.length - (gateIndex + 1)) := by
      show (program.instructions.take gateIndex ++
          (program.instructions.drop (gateIndex + 1)).map
            (fun instruction => instruction.substituteWire (inputCount + gateIndex) replacement)).length = _
      rw [List.length_append, List.length_map, List.length_take, List.length_drop]
      omega
    rw [lengthEq]
    obtain (⟨oldMember, below⟩ | ⟨oldMember, above⟩ | ⟨oldMember, reading⟩) :=
      WireLiteral.mem_references_substituteWire member
    · have oldBound := computes.1 source oldMember
      omega
    · have oldBound := computes.1 (source + 1) oldMember
      omega
    · have bound := replacementBound source oldMember
      omega
  · intro inputs
    obtain ⟨assignment, agrees, consistent, correct⟩ := computes.2 inputs
    refine ⟨wireCompress (inputCount + gateIndex) assignment, ?_, ?_, ?_⟩
    · intro index
      have below : index.val < inputCount + gateIndex := by
        have bound := index.isLt
        omega
      rw [wireCompress_apply, if_pos below, agrees index]
    · exact program.consistent_eliminateGate gateIndexBound replacement replacementBound
        assignment consistent (wireValue assignment consistent)
    · rw [WireLiteral.evaluate_substituteWire (literal := output) (inputCount + gateIndex) replacement
        assignment (wireCompress (inputCount + gateIndex) assignment)
        (wireCompress_apply (inputCount + gateIndex) assignment)
        (wireValue assignment consistent) replacementBound]
      exact correct

/-- 列表中的元素出现在某个下标处。 -/
theorem exists_get_eq {list : List GeneralInstruction} {instruction : GeneralInstruction}
    (member : instruction ∈ list) :
    ∃ index : Fin list.length, list.get index = instruction := by
  obtain ⟨index, getEquality⟩ :=
    (List.exists_mem_iff_get (p := fun element => element = instruction)).mp
      ⟨instruction, member, rfl⟩
  exact ⟨index, getEquality⟩

/-- 任意程序可归一化为全计费程序：代价不增，实现的函数不变。 -/
theorem normalize (program : GeneralProgram inputCount) (output : WireLiteral)
    (target : (Fin inputCount → Bool) → Bool)
    (computes : program.Computes output target) :
    ∃ (normalized : GeneralProgram inputCount) (normalizedOutput : WireLiteral),
      (∀ instruction ∈ normalized.instructions, instruction.paid = true) ∧
        normalized.cost ≤ program.cost ∧
        normalized.Computes normalizedOutput target := by
  have key : ∀ (length : Nat) (source : GeneralProgram inputCount) (sourceOutput : WireLiteral)
      (sourceTarget : (Fin inputCount → Bool) → Bool),
      source.instructions.length = length →
      source.Computes sourceOutput sourceTarget →
      ∃ (normalized : GeneralProgram inputCount) (normalizedOutput : WireLiteral),
        (∀ instruction ∈ normalized.instructions, instruction.paid = true) ∧
          normalized.cost ≤ source.cost ∧
          normalized.Computes normalizedOutput sourceTarget := by
    intro length
    induction length using Nat.strong_induction_on with
    | ind length inductionHypothesis =>
        intro source sourceOutput sourceTarget lengthEquality computes
        by_cases allPaid : ∀ instruction ∈ source.instructions, instruction.paid = true
        · exact ⟨source, sourceOutput, allPaid, Nat.le_refl _, computes⟩
        · push Not at allPaid
          obtain ⟨unpaidInstruction, member, unpaid⟩ := allPaid
          simp at unpaid
          obtain ⟨gateIndex, getEquality⟩ := exists_get_eq member
          have gateIndexBound : gateIndex.val < source.instructions.length := gateIndex.isLt
          obtain ⟨replacement, referencesBound, replacementCorrect⟩ :=
            GeneralInstruction.exists_literal_of_unpaid unpaidInstruction unpaid
          have replacementBound : ∀ index ∈ replacement.references,
              index < inputCount + gateIndex.val := by
            intro index indexMember
            have reading : index ∈ (source.instructions.get gateIndex).references := by
              rw [getEquality]
              exact referencesBound index indexMember
            exact source.wellFormed gateIndex index reading
          have wireValue : ∀ assignment, source.Consistent assignment →
              assignment (inputCount + gateIndex.val) = replacement.evaluate assignment := by
            intro assignment consistent
            rw [consistent gateIndex, getEquality, replacementCorrect assignment]
          have lengthDrop :
              (source.eliminateGate gateIndex.val replacement replacementBound).instructions.length <
                length := by
            have gateLt : gateIndex.val < source.instructions.length := gateIndex.isLt
            have total : (source.eliminateGate gateIndex.val replacement replacementBound).instructions.length =
                gateIndex.val + (source.instructions.length - (gateIndex.val + 1)) := by
              show (source.instructions.take gateIndex.val ++
                  (source.instructions.drop (gateIndex.val + 1)).map
                    (fun (instruction : GeneralInstruction) =>
                      instruction.substituteWire (inputCount + gateIndex.val) replacement)).length = _
              rw [List.length_append, List.length_map, List.length_take, List.length_drop]
              omega
            omega
          obtain ⟨normalized, normalizedOutput, paidAll, costBound, normalizedComputes⟩ :=
            inductionHypothesis
              (source.eliminateGate gateIndex.val replacement replacementBound).instructions.length
              lengthDrop (source.eliminateGate gateIndex.val replacement replacementBound)
              (sourceOutput.substituteWire (inputCount + gateIndex.val) replacement) sourceTarget rfl
              (source.computes_eliminateGate gateIndexBound replacement replacementBound
                sourceOutput computes wireValue)
          exact ⟨normalized, normalizedOutput, paidAll,
            costBound.trans
              (source.cost_eliminateGate_le gateIndex.val replacement replacementBound),
            normalizedComputes⟩
  exact key program.instructions.length program output target rfl computes

end GeneralProgram

end DeltaCircuit.BooleanComplexity
