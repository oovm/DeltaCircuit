/-
# PARITY 的 DNF 指数下界

文字（literal）固定一个输入比特，项（term）是文字的合取，
DNF 是项的析取。

若一个项满足某个 PARITY-true 输入，却没有提及某个输入位置，
翻转该位置后项仍然成立，但 PARITY 变为 false，与 DNF 正确性矛盾。
因此每个这样的项必须提及全部位置，也就至多满足一个输入。

固定尾部的 `n` 个自由位，并适当选择首位，可以得到 `2^n` 个
PARITY-true 输入。每个输入都需要一个不同的项，故 DNF 至少有 `2^n` 项。
-/
import DeltaCircuitBooleanComplexity.Parity
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

namespace DeltaCircuit.BooleanComplexity

/-- 文字：要求某个位置等于 `value`。 -/
structure Literal (inputCount : Nat) where
  index : Fin inputCount
  value : Bool
  deriving DecidableEq

namespace Literal

def Holds (literal : Literal inputCount) (values : Fin inputCount → Bool) : Prop :=
  values literal.index = literal.value

end Literal

/-- 合取项：文字列表。 -/
abbrev Term (inputCount : Nat) := List (Literal inputCount)

/-- 析取范式：项列表。 -/
abbrev Dnf (inputCount : Nat) := List (Term inputCount)

namespace Term

/-- 项的所有文字同时成立。 -/
def Holds (term : Term inputCount) (values : Fin inputCount → Bool) : Prop :=
  ∀ literal ∈ term, literal.Holds values

/-- 项是否提及某个输入位置。 -/
def Mentions (term : Term inputCount) (index : Fin inputCount) : Prop :=
  ∃ literal ∈ term, literal.index = index

/-- 若项未提及 `index`，翻转该位置不影响项的成立性。 -/
theorem holds_flip_of_not_mentions (term : Term inputCount)
    (values : Fin inputCount → Bool) (index : Fin inputCount)
    (notMentioned : ¬ term.Mentions index) (holds : term.Holds values) :
    term.Holds (flipInput values index) := by
  intro literal member
  have literalDifferent : literal.index ≠ index := by
    intro equality
    exact notMentioned ⟨literal, member, equality⟩
  have original := holds literal member
  unfold Literal.Holds at *
  rw [flipInput_other values literalDifferent]
  exact original

/-- 若项提及全部位置且满足两个输入，则两个输入相同。 -/
theorem eq_of_mentions_all (term : Term inputCount)
    (values other : Fin inputCount → Bool)
    (holdsValues : term.Holds values) (holdsOther : term.Holds other)
    (mentionsAll : ∀ index, term.Mentions index) : values = other := by
  funext index
  obtain ⟨literal, member, literalIndex⟩ := mentionsAll index
  have first := holdsValues literal member
  have second := holdsOther literal member
  unfold Literal.Holds at first second
  rw [← literalIndex, first, second]

end Term

namespace Dnf

/-- DNF 接受输入：至少一个项成立。 -/
def Accepts (dnf : Dnf inputCount) (values : Fin inputCount → Bool) : Prop :=
  ∃ term ∈ dnf, term.Holds values

/-- DNF 正确计算 PARITY。 -/
def ComputesParity (dnf : Dnf inputCount) : Prop :=
  ∀ values, dnf.Accepts values ↔ parity inputCount values = true

end Dnf

/-- 给定 `n` 个尾部位，选择首位使 `(首位, tail)` 的 PARITY 恒为 true。 -/
def parityTrueCompletion (tail : Fin inputCount → Bool) :
    Fin (inputCount + 1) → Bool :=
  Fin.cases (!(parity inputCount tail)) tail

@[simp] theorem parityTrueCompletion_parity (tail : Fin inputCount → Bool) :
    parity (inputCount + 1) (parityTrueCompletion tail) = true := by
  simp [parity, parityTrueCompletion]

theorem parityTrueCompletion_injective :
    Function.Injective (parityTrueCompletion (inputCount := inputCount)) := by
  intro left right equality
  funext index
  have valueEquality := congrFun equality index.succ
  simpa [parityTrueCompletion] using valueEquality

/-- 正确 DNF 中，覆盖一个真输入的项必须提及全部位置。 -/
theorem term_mentions_all_of_accepts_parity_true
    (dnf : Dnf (inputCount + 1)) (correct : dnf.ComputesParity)
    (tail : Fin inputCount → Bool) (term : Term (inputCount + 1))
    (member : term ∈ dnf) (holds : term.Holds (parityTrueCompletion tail)) :
    ∀ index, term.Mentions index := by
  intro index
  by_contra notMentioned
  let values := parityTrueCompletion tail
  have flippedHolds := term.holds_flip_of_not_mentions values index notMentioned holds
  have flippedAccepted : dnf.Accepts (flipInput values index) :=
    ⟨term, member, flippedHolds⟩
  have flippedParityTrue := (correct (flipInput values index)).mp flippedAccepted
  have parityChanged := parity_flip (inputCount + 1) values index
  have originalParity : parity (inputCount + 1) values = true :=
    parityTrueCompletion_parity tail
  rw [originalParity] at parityChanged
  have flippedParityFalse : parity (inputCount + 1) (flipInput values index) = false := by
    simpa using parityChanged
  have flippedCorrect := correct (flipInput values index)
  rw [flippedParityFalse] at flippedCorrect
  have notAccepted := flippedCorrect.not.mpr (by simp)
  exact notAccepted flippedAccepted

/-- 同一个项不可能覆盖两个不同的 PARITY-true 完成。 -/
theorem same_term_completion_unique
    (dnf : Dnf (inputCount + 1)) (correct : dnf.ComputesParity)
    (left right : Fin inputCount → Bool)
    (term : Term (inputCount + 1)) (member : term ∈ dnf)
    (leftHolds : term.Holds (parityTrueCompletion left))
    (rightHolds : term.Holds (parityTrueCompletion right)) : left = right := by
  have mentionsAll := term_mentions_all_of_accepts_parity_true dnf correct left
    term member leftHolds
  have completionEquality := term.eq_of_mentions_all
    (parityTrueCompletion left) (parityTrueCompletion right)
    leftHolds rightHolds mentionsAll
  exact parityTrueCompletion_injective completionEquality

/-- 为每个 PARITY-true 完成选择一个满足它的项的下标。 -/
noncomputable def coveringTermIndex (dnf : Dnf (inputCount + 1))
    (correct : dnf.ComputesParity) (tail : Fin inputCount → Bool) : Nat :=
  Classical.choose (show ∃ index : Nat, ∃ term ∈ dnf,
    term.Holds (parityTrueCompletion tail) ∧ dnf[index]? = some term from by
      have accepted := (correct (parityTrueCompletion tail)).mpr
        (parityTrueCompletion_parity tail)
      obtain ⟨term, member, holds⟩ := accepted
      obtain ⟨index, indexEquality⟩ := List.mem_iff_getElem?.mp member
      refine ⟨index, term, member, holds, ?_⟩
      simpa using indexEquality)

theorem coveringTermIndex_spec (dnf : Dnf (inputCount + 1))
    (correct : dnf.ComputesParity) (tail : Fin inputCount → Bool) :
    ∃ term ∈ dnf, term.Holds (parityTrueCompletion tail) ∧
      dnf[coveringTermIndex dnf correct tail]? = some term :=
  Classical.choose_spec (show ∃ index : Nat, ∃ term ∈ dnf,
    term.Holds (parityTrueCompletion tail) ∧ dnf[index]? = some term from by
      have accepted := (correct (parityTrueCompletion tail)).mpr
        (parityTrueCompletion_parity tail)
      obtain ⟨term, member, holds⟩ := accepted
      obtain ⟨index, indexEquality⟩ := List.mem_iff_getElem?.mp member
      refine ⟨index, term, member, holds, ?_⟩
      simpa using indexEquality)

/-- 不同完成不可能选中同一个项下标。 -/
theorem coveringTermIndex_injective (dnf : Dnf (inputCount + 1))
    (correct : dnf.ComputesParity) :
    Function.Injective (coveringTermIndex dnf correct) := by
  intro left right sameIndex
  obtain ⟨leftTerm, leftMember, leftHolds, leftIndex⟩ :=
    coveringTermIndex_spec dnf correct left
  obtain ⟨rightTerm, rightMember, rightHolds, rightIndex⟩ :=
    coveringTermIndex_spec dnf correct right
  rw [sameIndex] at leftIndex
  have termEquality : leftTerm = rightTerm := Option.some.inj (leftIndex.symm.trans rightIndex)
  subst rightTerm
  exact same_term_completion_unique dnf correct left right leftTerm leftMember
    leftHolds rightHolds

/-- 正确计算 PARITY 的 DNF 至少有 `2^n` 个项（输入总数为 `n+1`）。 -/
theorem dnf_length_lower_bound (dnf : Dnf (inputCount + 1))
    (correct : dnf.ComputesParity) : 2 ^ inputCount ≤ dnf.length := by
  have injective := coveringTermIndex_injective dnf correct
  have indexBound (tail : Fin inputCount → Bool) :
      coveringTermIndex dnf correct tail < dnf.length := by
    obtain ⟨term, _, _, indexEquality⟩ := coveringTermIndex_spec dnf correct tail
    exact List.getElem?_eq_some_iff.mp indexEquality |>.1
  let indexFunction : (Fin inputCount → Bool) → Fin dnf.length :=
    fun tail => ⟨coveringTermIndex dnf correct tail, indexBound tail⟩
  have indexInjective : Function.Injective indexFunction := by
    intro left right equality
    apply injective
    exact congrArg Fin.val equality
  have cardinality := Fintype.card_le_of_injective indexFunction indexInjective
  rw [Fintype.card_fin] at cardinality
  simpa only [Fintype.card_pi_const, Fintype.card_bool] using cardinality

end DeltaCircuit.BooleanComplexity
