/-
# PARITY 的 CNF 指数下界

与 DNF 对偶：CNF 是子句的合取，子句是文字的析取。

若一个子句拒绝某个 PARITY-false 输入却没有提及某个变量，
翻转该变量后子句仍然拒绝它，但 PARITY 变为 true，与 CNF 正确性矛盾。
因此每个拒绝 PARITY-false 输入的子句必须提及全部变量，
也就至多拒绝一个输入。

固定尾部的 `n` 个自由位，并选择首位使 PARITY 为 false，
得到 `2^n` 个 PARITY-false 输入，故 CNF 至少有 `2^n` 个子句。
-/
import DeltaCircuitBooleanComplexity.DnfParityLowerBound
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

namespace DeltaCircuit.BooleanComplexity

/-- 子句：文字的析取。 -/
abbrev Clause (inputCount : Nat) := List (Literal inputCount)

/-- 合取范式：子句列表。 -/
abbrev Cnf (inputCount : Nat) := List (Clause inputCount)

namespace Clause

/-- 子句被满足：至少一个文字成立。 -/
def Satisfied (clause : Clause inputCount) (values : Fin inputCount → Bool) : Prop :=
  ∃ literal ∈ clause, literal.Holds values

/-- 子句是否提及某个输入位置。 -/
def Mentions (clause : Clause inputCount) (index : Fin inputCount) : Prop :=
  ∃ literal ∈ clause, literal.index = index

/-- 未提及某位置时，翻转该位置不改变子句的满足状态。 -/
theorem not_satisfied_flip_of_not_mentions (clause : Clause inputCount)
    (values : Fin inputCount → Bool) (index : Fin inputCount)
    (notSatisfied : ¬ clause.Satisfied values)
    (notMentioned : ¬ clause.Mentions index) :
    ¬ clause.Satisfied (flipInput values index) := by
  intro flippedSatisfied
  obtain ⟨literal, member, flippedHolds⟩ := flippedSatisfied
  have literalDifferent : literal.index ≠ index := by
    intro equality
    exact notMentioned ⟨literal, member, equality⟩
  have originalHolds : literal.Holds values := by
    unfold Literal.Holds at *
    rw [flipInput_other values literalDifferent] at flippedHolds
    exact flippedHolds
  exact notSatisfied ⟨literal, member, originalHolds⟩

/-- 提及全部位置的子句至多拒绝一个输入。 -/
theorem eq_of_mentions_all_of_not_satisfied (clause : Clause inputCount)
    (values other : Fin inputCount → Bool)
    (valuesRejected : ¬ clause.Satisfied values)
    (otherRejected : ¬ clause.Satisfied other)
    (mentionsAll : ∀ index, clause.Mentions index) : values = other := by
  funext index
  obtain ⟨literal, member, literalIndex⟩ := mentionsAll index
  have valuesLiteral : values index = !(literal.value) := by
    cases valueCase : literal.value <;> cases inputCase : values index
    · exfalso
      apply valuesRejected
      refine ⟨literal, member, ?_⟩
      unfold Literal.Holds
      rw [literalIndex, inputCase, valueCase]
    · rfl
    · rfl
    · exfalso
      apply valuesRejected
      refine ⟨literal, member, ?_⟩
      unfold Literal.Holds
      rw [literalIndex, inputCase, valueCase]
  have otherLiteral : other index = !(literal.value) := by
    cases valueCase : literal.value <;> cases inputCase : other index
    · exfalso
      apply otherRejected
      refine ⟨literal, member, ?_⟩
      unfold Literal.Holds
      rw [literalIndex, inputCase, valueCase]
    · rfl
    · rfl
    · exfalso
      apply otherRejected
      refine ⟨literal, member, ?_⟩
      unfold Literal.Holds
      rw [literalIndex, inputCase, valueCase]
  rw [valuesLiteral, otherLiteral]

end Clause

namespace Cnf

/-- CNF 接受输入：所有子句都被满足。 -/
def Accepts (cnf : Cnf inputCount) (values : Fin inputCount → Bool) : Prop :=
  ∀ clause ∈ cnf, clause.Satisfied values

/-- CNF 正确计算 PARITY。 -/
def ComputesParity (cnf : Cnf inputCount) : Prop :=
  ∀ values, cnf.Accepts values ↔ parity inputCount values = true

end Cnf

/-- 选择首位使 `(首位, tail)` 的 PARITY 为 false。 -/
def parityFalseCompletion (tail : Fin inputCount → Bool) :
    Fin (inputCount + 1) → Bool :=
  Fin.cases (parity inputCount tail) tail

@[simp] theorem parityFalseCompletion_parity (tail : Fin inputCount → Bool) :
    parity (inputCount + 1) (parityFalseCompletion tail) = false := by
  simp [parity, parityFalseCompletion]

theorem parityFalseCompletion_injective :
    Function.Injective (parityFalseCompletion (inputCount := inputCount)) := by
  intro left right equality
  funext index
  have valueEquality := congrFun equality index.succ
  simpa [parityFalseCompletion] using valueEquality

/-- 正确 CNF 中，拒绝一个 false 输入的子句必须提及全部位置。 -/
theorem clause_mentions_all_of_rejects_parity_false
    (cnf : Cnf (inputCount + 1)) (correct : cnf.ComputesParity)
    (tail : Fin inputCount → Bool) (clause : Clause (inputCount + 1))
    (member : clause ∈ cnf)
    (rejected : ¬ clause.Satisfied (parityFalseCompletion tail)) :
    ∀ index, clause.Mentions index := by
  intro index
  by_contra notMentioned
  have flippedRejected := clause.not_satisfied_flip_of_not_mentions
    (parityFalseCompletion tail) index rejected notMentioned
  have flippedParityTrue :
      parity (inputCount + 1) (flipInput (parityFalseCompletion tail) index) = true := by
    have changed := parity_flip (inputCount + 1) (parityFalseCompletion tail) index
    rw [parityFalseCompletion_parity] at changed
    simpa using changed
  have accepted := (correct (flipInput (parityFalseCompletion tail) index)).mpr
    flippedParityTrue
  exact flippedRejected (accepted clause member)

/-- 同一个子句不可能拒绝两个不同的 PARITY-false 完成。 -/
theorem same_clause_completion_unique
    (cnf : Cnf (inputCount + 1)) (correct : cnf.ComputesParity)
    (left right : Fin inputCount → Bool)
    (clause : Clause (inputCount + 1)) (member : clause ∈ cnf)
    (leftRejected : ¬ clause.Satisfied (parityFalseCompletion left))
    (rightRejected : ¬ clause.Satisfied (parityFalseCompletion right)) :
    left = right := by
  have mentionsAll := clause_mentions_all_of_rejects_parity_false cnf correct left
    clause member leftRejected
  have completionEquality := clause.eq_of_mentions_all_of_not_satisfied
    (parityFalseCompletion left) (parityFalseCompletion right)
    leftRejected rightRejected mentionsAll
  exact parityFalseCompletion_injective completionEquality

/-- 为每个 PARITY-false 完成选择一个拒绝它的子句下标。 -/
noncomputable def coveringClauseIndex (cnf : Cnf (inputCount + 1))
    (correct : cnf.ComputesParity) (tail : Fin inputCount → Bool) : Nat :=
  Classical.choose (show ∃ index : Nat, ∃ clause ∈ cnf,
    ¬ clause.Satisfied (parityFalseCompletion tail) ∧ cnf[index]? = some clause from by
      have notAccepted : ¬ cnf.Accepts (parityFalseCompletion tail) := by
        intro accepted
        have parityTrue := (correct (parityFalseCompletion tail)).mp accepted
        rw [parityFalseCompletion_parity] at parityTrue
        exact Bool.noConfusion parityTrue
      have existsRejected : ∃ clause ∈ cnf,
          ¬ clause.Satisfied (parityFalseCompletion tail) := by
        by_contra none
        apply notAccepted
        intro clause member
        by_contra rejected
        exact none ⟨clause, member, rejected⟩
      obtain ⟨clause, member, rejected⟩ := existsRejected
      obtain ⟨index, indexEquality⟩ := List.mem_iff_getElem?.mp member
      refine ⟨index, clause, member, rejected, ?_⟩
      simpa using indexEquality)

theorem coveringClauseIndex_spec (cnf : Cnf (inputCount + 1))
    (correct : cnf.ComputesParity) (tail : Fin inputCount → Bool) :
    ∃ clause ∈ cnf, ¬ clause.Satisfied (parityFalseCompletion tail) ∧
      cnf[coveringClauseIndex cnf correct tail]? = some clause :=
  Classical.choose_spec (show ∃ index : Nat, ∃ clause ∈ cnf,
    ¬ clause.Satisfied (parityFalseCompletion tail) ∧ cnf[index]? = some clause from by
      have notAccepted : ¬ cnf.Accepts (parityFalseCompletion tail) := by
        intro accepted
        have parityTrue := (correct (parityFalseCompletion tail)).mp accepted
        rw [parityFalseCompletion_parity] at parityTrue
        exact Bool.noConfusion parityTrue
      have existsRejected : ∃ clause ∈ cnf,
          ¬ clause.Satisfied (parityFalseCompletion tail) := by
        by_contra none
        apply notAccepted
        intro clause member
        by_contra rejected
        exact none ⟨clause, member, rejected⟩
      obtain ⟨clause, member, rejected⟩ := existsRejected
      obtain ⟨index, indexEquality⟩ := List.mem_iff_getElem?.mp member
      refine ⟨index, clause, member, rejected, ?_⟩
      simpa using indexEquality)

/-- 不同完成不可能选中同一个子句下标。 -/
theorem coveringClauseIndex_injective (cnf : Cnf (inputCount + 1))
    (correct : cnf.ComputesParity) :
    Function.Injective (coveringClauseIndex cnf correct) := by
  intro left right sameIndex
  obtain ⟨leftClause, leftMember, leftRejected, leftIndex⟩ :=
    coveringClauseIndex_spec cnf correct left
  obtain ⟨rightClause, rightMember, rightRejected, rightIndex⟩ :=
    coveringClauseIndex_spec cnf correct right
  rw [sameIndex] at leftIndex
  have clauseEquality : leftClause = rightClause :=
    Option.some.inj (leftIndex.symm.trans rightIndex)
  subst rightClause
  exact same_clause_completion_unique cnf correct left right leftClause leftMember
    leftRejected rightRejected

/-- 正确计算 PARITY 的 CNF 至少有 `2^n` 个子句（输入总数为 `n+1`）。 -/
theorem cnf_length_lower_bound (cnf : Cnf (inputCount + 1))
    (correct : cnf.ComputesParity) : 2 ^ inputCount ≤ cnf.length := by
  have injective := coveringClauseIndex_injective cnf correct
  have indexBound (tail : Fin inputCount → Bool) :
      coveringClauseIndex cnf correct tail < cnf.length := by
    obtain ⟨clause, _, _, indexEquality⟩ := coveringClauseIndex_spec cnf correct tail
    exact List.getElem?_eq_some_iff.mp indexEquality |>.1
  let indexFunction : (Fin inputCount → Bool) → Fin cnf.length :=
    fun tail => ⟨coveringClauseIndex cnf correct tail, indexBound tail⟩
  have indexInjective : Function.Injective indexFunction := by
    intro left right equality
    apply injective
    exact congrArg Fin.val equality
  have cardinality := Fintype.card_le_of_injective indexFunction indexInjective
  rw [Fintype.card_fin] at cardinality
  simpa only [Fintype.card_pi_const, Fintype.card_bool] using cardinality

end DeltaCircuit.BooleanComplexity
