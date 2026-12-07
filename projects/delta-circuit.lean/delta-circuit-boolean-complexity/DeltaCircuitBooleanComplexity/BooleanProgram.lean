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

end BooleanProgram

end DeltaCircuit.BooleanComplexity
