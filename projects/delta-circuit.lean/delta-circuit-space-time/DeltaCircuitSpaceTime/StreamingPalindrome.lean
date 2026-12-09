/-
# 回文串单向流式空间下界

单向流式算法读完前一半后只剩 `S` 比特状态，后一半只能通过这 `S` 比特
与状态交互。把前一半记为 `x`、后一半倒序记为 `y`，回文条件恰好是 `x = y`。
于是任何回文串流式算法都给出一个同宽度的流式 equality 判定器，
套用 `StreamingEqualityDecider.width_lower_bound` 即得 `S ≥ n / 2`。

本文件用两段式接口固定“前半段状态 + 后半段判定”的算法形状；
这正是单向流式算法在中点处的截面。
-/
import DeltaCircuitSpaceTime.StreamingEquality

namespace DeltaCircuit.SpaceTime

/-- 把前一半 `left` 与后一半的倒序 `right` 拼成完整输入。 -/
def combine {half : Nat} (left right : Fin half → Bool) : Fin (2 * half) → Bool :=
  fun index =>
    if below : index.val < half then
      left ⟨index.val, below⟩
    else
      right ⟨2 * half - 1 - index.val, by omega⟩

/-- 完整输入在每一对镜像位置上都相等，即是一个回文串。 -/
def isPalindromeInput {half : Nat} (left right : Fin half → Bool) : Prop :=
  ∀ index : Fin half,
    combine left right ⟨index.val, by omega⟩ =
      combine left right ⟨2 * half - 1 - index.val, by omega⟩

/-- 镜像对称等价于前后两半互为倒序，即 `left = right`。 -/
theorem isPalindromeInput_iff {half : Nat} (left right : Fin half → Bool) :
    isPalindromeInput left right ↔ left = right := by
  constructor
  · intro palindrome
    funext index
    have mirrored := palindrome index
    have leftSide : combine left right ⟨index.val, by omega⟩ = left index := by
      simp [combine, index.isLt]
    have rightSide : combine left right ⟨2 * half - 1 - index.val, by omega⟩ =
        right index := by
      have notBelow : ¬ (2 * half - 1 - index.val) < half := by omega
      simp only [combine, notBelow, ↓reduceDIte]
      exact congrArg right (Fin.ext (Nat.sub_sub_self (by omega)))
    rw [leftSide, rightSide] at mirrored
    exact mirrored
  · intro same
    subst same
    intro index
    have leftSide : combine left left ⟨index.val, by omega⟩ = left index := by
      simp [combine, index.isLt]
    have rightSide : combine left left ⟨2 * half - 1 - index.val, by omega⟩ =
        left index := by
      have notBelow : ¬ (2 * half - 1 - index.val) < half := by omega
      simp only [combine, notBelow, ↓reduceDIte]
      exact congrArg left (Fin.ext (Nat.sub_sub_self (by omega)))
    rw [leftSide, rightSide]

/-- 单向流式回文算法在中点处的截面：前半段决定状态，后半段与状态决定输出。 -/
structure StreamingPalindromeChecker (half width : Nat) where
  aliceState : (Fin half → Bool) → RegisterState width
  bobOutput : RegisterState width → (Fin half → Bool) → Bool
  correct : ∀ left right,
    (bobOutput (aliceState left) right = true) ↔ isPalindromeInput left right

namespace StreamingPalindromeChecker

variable {half width : Nat}

/-- 回文判定器直接给出一个流式 equality 判定器。 -/
def toEqualityDecider (checker : StreamingPalindromeChecker half width) :
    StreamingEqualityDecider half width where
  aliceState := checker.aliceState
  bobOutput := checker.bobOutput
  correct := by
    intro left right
    have targetIff :
        (checker.bobOutput (checker.aliceState left) right = true) ↔ left = right :=
      (checker.correct left right).trans (isPalindromeInput_iff left right)
    cases outputChoice : checker.bobOutput (checker.aliceState left) right
    · have notEqual : ¬ left = right := by
        intro same
        have shouldBeTrue := targetIff.mpr same
        rw [outputChoice] at shouldBeTrue
        exact Bool.noConfusion shouldBeTrue
      simp [notEqual]
    · have equal : left = right := targetIff.mp outputChoice
      simp [equal]

/-- 长度 `2 * half` 的回文串单向流式算法至少需要 `half` 比特空间。 -/
theorem width_lower_bound (checker : StreamingPalindromeChecker half width) :
    half ≤ width :=
  StreamingEqualityDecider.width_lower_bound checker.toEqualityDecider

/-- 写成总长度的形式：`n ≤ 2 * S`。 -/
theorem length_le_two_mul_width (checker : StreamingPalindromeChecker half width) :
    2 * half ≤ 2 * width :=
  Nat.mul_le_mul_left 2 checker.width_lower_bound

end StreamingPalindromeChecker

end DeltaCircuit.SpaceTime
