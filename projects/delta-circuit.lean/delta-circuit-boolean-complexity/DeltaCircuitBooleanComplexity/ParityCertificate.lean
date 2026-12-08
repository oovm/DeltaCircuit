/-
# PARITY 的证书复杂度

部分赋值是一组“位置 = 值”的约束。若所有与它一致的输入都得到同一个
函数值，则它为该输入颁发证书。

PARITY 的证书必须固定全部输入：若漏掉一个位置，翻转该位置后证书仍然一致，
但 PARITY 必然翻转。因此任意证书长度都至少为 `n`。
-/
import DeltaCircuitBooleanComplexity.Parity
import Mathlib.Data.Fintype.Card

namespace DeltaCircuit.BooleanComplexity

/-- 部分赋值：若干“位置 = 值”的约束。 -/
structure PartialAssignment (inputCount : Nat) where
  entries : List (Fin inputCount × Bool)

namespace PartialAssignment

variable {inputCount : Nat}

/-- 输入与部分赋值一致。 -/
def Consistent (certificate : PartialAssignment inputCount)
    (values : Fin inputCount → Bool) : Prop :=
  ∀ entry ∈ certificate.entries, values entry.1 = entry.2

/-- 部分赋值为 `values` 上的函数值颁发证书。 -/
def Certifies (certificate : PartialAssignment inputCount)
    (function : (Fin inputCount → Bool) → Bool)
    (values : Fin inputCount → Bool) : Prop :=
  ∀ other, certificate.Consistent other → function other = function values

/-- 部分赋值涉及的位置集合。 -/
def assignedIndices (certificate : PartialAssignment inputCount) :
    Finset (Fin inputCount) :=
  (certificate.entries.map Prod.fst).toFinset

theorem assignedIndices_card_le_length (certificate : PartialAssignment inputCount) :
    certificate.assignedIndices.card ≤ certificate.entries.length := by
  simpa [assignedIndices] using List.toFinset_card_le (certificate.entries.map Prod.fst)

end PartialAssignment

/-- 若部分赋值未固定 `index`，翻转该位置仍保持一致。 -/
theorem consistent_flip_of_not_assigned
    (certificate : PartialAssignment inputCount)
    (values : Fin inputCount → Bool) (index : Fin inputCount)
    (consistent : certificate.Consistent values)
    (notAssigned : index ∉ certificate.assignedIndices) :
    certificate.Consistent (flipInput values index) := by
  intro entry member
  have entryAssigned : entry.1 ∈ certificate.assignedIndices := by
    unfold PartialAssignment.assignedIndices
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨entry, member, rfl⟩)
  have entryDifferent : entry.1 ≠ index := by
    intro equality
    apply notAssigned
    simpa [equality] using entryAssigned
  unfold PartialAssignment.Consistent at consistent
  rw [flipInput_other values entryDifferent]
  exact consistent entry member

/-- 任意 PARITY 证书都必须固定全部输入。 -/
theorem parity_certificate_length_lower_bound
    (certificate : PartialAssignment inputCount)
    (values : Fin inputCount → Bool)
    (consistent : certificate.Consistent values)
    (certifies : certificate.Certifies (parity inputCount) values) :
    inputCount ≤ certificate.entries.length := by
  by_contra short
  push Not at short
  have indexBound := certificate.assignedIndices_card_le_length
  have notAll : ∃ index : Fin inputCount, index ∉ certificate.assignedIndices := by
    by_contra none
    push Not at none
    have universal : certificate.assignedIndices = Finset.univ :=
      Finset.eq_univ_of_forall none
    have cardinality := congrArg Finset.card universal
    simp only [Finset.card_fin] at cardinality
    omega
  obtain ⟨index, notAssigned⟩ := notAll
  have flippedConsistent := consistent_flip_of_not_assigned certificate values index
    consistent notAssigned
  have sameParity := certifies (flipInput values index) flippedConsistent
  have changed := parity_flip inputCount values index
  cases parityValue : parity inputCount values
  · rw [parityValue] at sameParity changed
    simp at changed
    exact Bool.false_ne_true (sameParity.symm.trans changed)
  · rw [parityValue] at sameParity changed
    simp at changed
    exact Bool.false_ne_true ((sameParity.symm.trans changed).symm)

end DeltaCircuit.BooleanComplexity
