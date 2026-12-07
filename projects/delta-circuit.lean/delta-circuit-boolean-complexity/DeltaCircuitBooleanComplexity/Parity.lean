/-
# PARITY 的扰动敏感性

本文件固定布尔立方体上的输入翻转算子，并证明：

`parity (x ⊕ eᵢ) = ¬ parity x`

因此 PARITY 对每一个输入比特都敏感。这是 AC⁰[2] / NC¹ 一侧的透明性证据，
也是后续 NC⁰ 光锥上界与查询复杂度敌手论证的基准函数。
-/
import DeltaCircuitBooleanComplexity.Basic

namespace DeltaCircuit.BooleanComplexity

/-- 翻转指定输入比特，其余输入保持不变。 -/
def flipInput {inputCount : Nat} (values : Fin inputCount → Bool)
    (index : Fin inputCount) : Fin inputCount → Bool :=
  fun position => if position = index then !(values position) else values position

/-- 递归定义的 PARITY：相邻两项做 XOR。 -/
def parity : (inputCount : Nat) → (Fin inputCount → Bool) → Bool
  | 0, _ => false
  | inputCount + 1, values =>
      values 0 != parity inputCount (fun index => values index.succ)

theorem xor_not_left (left right : Bool) :
    ((Bool.not left) != right) = Bool.not (left != right) := by
  cases left <;> cases right <;> rfl

theorem xor_not_right (left right : Bool) :
    (left != (Bool.not right)) = Bool.not (left != right) := by
  cases left <;> cases right <;> rfl

@[simp] theorem flipInput_same {inputCount : Nat}
    (values : Fin inputCount → Bool) (index : Fin inputCount) :
    flipInput values index index = !(values index) := by
  simp [flipInput]

@[simp] theorem flipInput_other {inputCount : Nat}
    (values : Fin inputCount → Bool) {index position : Fin inputCount}
    (different : position ≠ index) :
    flipInput values index position = values position := by
  simp [flipInput, different]

/-- 翻转任意一个输入都会翻转 PARITY 的输出。 -/
theorem parity_flip (inputCount : Nat) (values : Fin inputCount → Bool)
    (index : Fin inputCount) :
    parity inputCount (flipInput values index) = !(parity inputCount values) := by
  induction inputCount with
  | zero => exact index.elim0
  | succ inputCount inductionHypothesis =>
      refine Fin.cases ?zeroCase ?succCase index
      · simp only [parity, flipInput_same]
        have tailUnchanged :
            (fun i : Fin inputCount => flipInput values 0 i.succ) =
              fun i => values i.succ := by
          funext i
          apply flipInput_other
          intro equality
          have valueEquality := congrArg Fin.val equality
          simp at valueEquality
        rw [tailUnchanged]
        exact xor_not_left (values 0) (parity inputCount fun i => values i.succ)
      · intro predecessor
        have headUnchanged :
            flipInput values predecessor.succ 0 = values 0 := by
          apply flipInput_other
          intro equality
          have valueEquality := congrArg Fin.val equality
          simp at valueEquality
        have tailFlipped :
            (fun i : Fin inputCount => flipInput values predecessor.succ i.succ) =
              flipInput (fun i => values i.succ) predecessor := by
          funext i
          by_cases equal : i = predecessor
          · subst equal
            simp [flipInput]
          · have succDifferent : i.succ ≠ predecessor.succ := by
              intro contradiction
              have valueEquality := congrArg Fin.val contradiction
              apply equal
              apply Fin.ext
              simpa using valueEquality
            simp [flipInput, equal, succDifferent]
        simp only [parity]
        rw [headUnchanged, tailFlipped, inductionHypothesis]
        exact xor_not_right
          (values 0)
          (parity inputCount (fun i => values i.succ))

/-- 函数对某个输入存在可检测的依赖。 -/
def DependsOn {inputCount : Nat} (function : (Fin inputCount → Bool) → Bool)
    (index : Fin inputCount) : Prop :=
  ∃ values, function (flipInput values index) ≠ function values

/-- PARITY 依赖全部输入比特。 -/
theorem parity_dependsOn (inputCount : Nat) (index : Fin inputCount) :
    DependsOn (parity inputCount) index := by
  let values : Fin inputCount → Bool := fun _ => false
  refine ⟨values, ?_⟩
  rw [parity_flip]
  cases parity inputCount values <;> decide

end DeltaCircuit.BooleanComplexity
