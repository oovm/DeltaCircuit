/-
# 输入限制下的 PARITY

随机限制把大部分输入固定，只留下少量自由变量。本文件先处理规范形式：
前 `freeCount` 个输入自由，其余输入固定。

关键结论与未限制时完全相同：翻转任意幸存变量都会翻转 PARITY。
后续任意有限子集的限制可先对输入做置换，再化归到这一规范形式。
-/
import DeltaCircuitBooleanComplexity.Parity

namespace DeltaCircuit.BooleanComplexity

/-- 前 `freeCount` 个变量自由、其余变量固定的输入限制。 -/
structure PrefixRestriction (sourceCount freeCount : Nat) where
  freeCount_le_sourceCount : freeCount ≤ sourceCount
  fixedValue : Fin sourceCount → Bool

namespace PrefixRestriction

variable {sourceCount freeCount : Nat}

/-- 把自由变量赋值延拓为完整输入。 -/
def extend (restriction : PrefixRestriction sourceCount freeCount)
    (values : Fin freeCount → Bool) : Fin sourceCount → Bool :=
  fun index =>
    if bound : index.val < freeCount then
      values ⟨index.val, bound⟩
    else
      restriction.fixedValue index

/-- 自由变量在完整输入中的位置。 -/
def freeIndex (restriction : PrefixRestriction sourceCount freeCount)
    (index : Fin freeCount) : Fin sourceCount :=
  ⟨index.val, Nat.lt_of_lt_of_le index.isLt restriction.freeCount_le_sourceCount⟩

@[simp] theorem extend_free (restriction : PrefixRestriction sourceCount freeCount)
    (values : Fin freeCount → Bool) (index : Fin freeCount) :
    restriction.extend values (restriction.freeIndex index) = values index := by
  simp [extend, freeIndex]

@[simp] theorem extend_fixed (restriction : PrefixRestriction sourceCount freeCount)
    (values : Fin freeCount → Bool) (index : Fin sourceCount)
    (notFree : freeCount ≤ index.val) :
    restriction.extend values index = restriction.fixedValue index := by
  have notLt : ¬index.val < freeCount := by omega
  simp [extend, notLt]

/-- 翻转一个自由变量，等价于在完整输入中翻转对应位置。 -/
theorem extend_flip (restriction : PrefixRestriction sourceCount freeCount)
    (values : Fin freeCount → Bool) (index : Fin freeCount) :
    restriction.extend (flipInput values index) =
      flipInput (restriction.extend values) (restriction.freeIndex index) := by
  funext position
  by_cases positionIsFree : position.val < freeCount
  · let freePosition : Fin freeCount := ⟨position.val, positionIsFree⟩
    have positionEq : position = restriction.freeIndex freePosition := by
      apply Fin.ext
      rfl
    by_cases same : freePosition = index
    · subst same
      rw [positionEq]
      simp only [extend_free, flipInput_same]
    · have freeDifferent : freePosition ≠ index := same
      have positionDifferent : position ≠ restriction.freeIndex index := by
        intro equality
        apply freeDifferent
        apply Fin.ext
        have positionValue := congrArg Fin.val equality
        exact positionValue
      simp only [extend, positionIsFree, ↓reduceDIte, flipInput, positionDifferent,
        ite_false]
      have indexDifferent : (⟨position.val, positionIsFree⟩ : Fin freeCount) ≠ index := by
        exact freeDifferent
      rw [ite_eq_right indexDifferent]
  · have notFree : freeCount ≤ position.val := by omega
    have positionDifferent : position ≠ restriction.freeIndex index := by
      intro equality
      have valueEquality := congrArg Fin.val equality
      simp [freeIndex] at valueEquality
      omega
    simp [extend, positionIsFree, flipInput, positionDifferent]

/-- 限制后的 PARITY 仍翻转任意幸存变量。 -/
theorem parity_extend_flip (restriction : PrefixRestriction sourceCount freeCount)
    (values : Fin freeCount → Bool) (index : Fin freeCount) :
    parity sourceCount
        (restriction.extend (flipInput values index)) =
      !(parity sourceCount (restriction.extend values)) := by
  rw [restriction.extend_flip]
  exact parity_flip sourceCount (restriction.extend values) (restriction.freeIndex index)

end PrefixRestriction

end DeltaCircuit.BooleanComplexity
