/-
# OR 的确定性查询下界

本文件不依赖具体决策树表示，而使用任意确定性查询策略的执行轨迹：

* `query` 根据已收到的 yes/no 答案选择下一个查询位置；
* `stop` 判断是否停止；
* `answer` 在停止时输出布尔答案。

只要沿全 false 输入的执行轨迹从未查询位置 `index`，
把该位置改成 true 不会改变任何答案，因此两条执行轨迹完全相同。
OR 在这两个输入上的正确答案分别是 false 与 true，矛盾。
-/
import DeltaCircuitBooleanComplexity.Parity
import Mathlib.Data.Fintype.Card

namespace DeltaCircuit.QueryComplexity

open DeltaCircuit.BooleanComplexity

/-- 全 false 输入。 -/
def allFalse (inputCount : Nat) : Fin inputCount → Bool := fun _ => false

/-- 仅 `index` 为 true 的输入。 -/
def singleTrue {inputCount : Nat} (index : Fin inputCount) : Fin inputCount → Bool :=
  flipInput (allFalse inputCount) index

@[simp] theorem singleTrue_same {inputCount : Nat} (index : Fin inputCount) :
    singleTrue index index = true := by
  simp [singleTrue, flipInput, allFalse]

@[simp] theorem singleTrue_other {inputCount : Nat}
    {index position : Fin inputCount} (different : position ≠ index) :
    singleTrue index position = false := by
  simp [singleTrue, flipInput, allFalse, different]

/-- 沿一条查询轨迹已经得到的答案序列。 -/
abbrev QueryHistory (inputCount : Nat) := List (Fin inputCount × Bool)

/-- 确定性查询策略：查询位置、停止条件与最终答案都只依赖历史。 -/
structure QueryStrategy (inputCount : Nat) where
  query : QueryHistory inputCount → Fin inputCount
  stop : QueryHistory inputCount → Bool
  answer : QueryHistory inputCount → Bool

namespace QueryStrategy

variable {inputCount : Nat}

/-- 输入在某段历史上的答案是否与实际查询一致。 -/
def HistoryConsistent (strategy : QueryStrategy inputCount)
    (values : Fin inputCount → Bool) (history : QueryHistory inputCount) : Prop :=
  match history with
  | [] => True
  | (position, response) :: rest =>
      response = values position ∧ HistoryConsistent strategy values rest

/-- 执行 `steps` 步后的历史。 -/
def historyAfter (strategy : QueryStrategy inputCount)
    (values : Fin inputCount → Bool) : Nat → QueryHistory inputCount
  | 0 => []
  | steps + 1 =>
      let previous := strategy.historyAfter values steps
      (strategy.query previous, values (strategy.query previous)) :: previous

/-- 一条历史中是否查询过 `index`。 -/
def HistoryQueries (index : Fin inputCount) : QueryHistory inputCount → Prop
  | [] => False
  | (position, _) :: rest => position = index ∨ HistoryQueries index rest

/-- 若历史从未查询 `index`，则该点为 false 不影响历史一致性。 -/
theorem historyConsistent_singleTrue_of_not_queried
    (strategy : QueryStrategy inputCount) (index : Fin inputCount)
    (history : QueryHistory inputCount)
    (consistent : strategy.HistoryConsistent (allFalse inputCount) history)
    (notQueried : ¬ HistoryQueries index history) :
    strategy.HistoryConsistent (singleTrue index) history := by
  induction history with
  | nil => exact True.intro
  | cons entry rest inductionHypothesis =>
      obtain ⟨position, response⟩ := entry
      obtain ⟨responseCorrect, restConsistent⟩ := consistent
      have positionDifferent : position ≠ index := by
        intro equality
        exact notQueried (Or.inl equality)
      have restNotQueried : ¬ HistoryQueries index rest := by
        intro queried
        exact notQueried (Or.inr queried)
      constructor
      · rw [responseCorrect, singleTrue_other positionDifferent]
        rfl
      · exact inductionHypothesis restConsistent restNotQueried

/-- 历史中出现的查询位置集合。 -/
def queriedIndices {inputCount : Nat} : QueryHistory inputCount → Finset (Fin inputCount)
  | [] => ∅
  | (position, _) :: rest => {position} ∪ queriedIndices rest

theorem mem_queriedIndices_iff {index : Fin inputCount}
    (history : QueryHistory inputCount) :
    index ∈ queriedIndices history ↔ HistoryQueries index history := by
  induction history with
  | nil => simp [queriedIndices, HistoryQueries]
  | cons entry rest inductionHypothesis =>
      obtain ⟨position, response⟩ := entry
      simp only [queriedIndices, Finset.mem_union, Finset.mem_singleton]
      rw [inductionHypothesis]
      exact or_congr eq_comm Iff.rfl

theorem queriedIndices_card_le_length {inputCount : Nat}
    (history : QueryHistory inputCount) :
    (queriedIndices history).card ≤ history.length := by
  induction history with
  | nil => simp [queriedIndices]
  | cons entry rest inductionHypothesis =>
      obtain ⟨position, response⟩ := entry
      simp only [List.length_cons]
      simp only [queriedIndices]
      exact le_trans (Finset.card_union_le _ _) (by
        have singletonCard : ({position} : Finset (Fin inputCount)).card = 1 := by simp
        rw [singletonCard]
        omega)

/-- 短于 `n` 的历史必有未查询位置。 -/
theorem exists_not_queried_of_length_lt_inputCount
    (history : QueryHistory inputCount) (short : history.length < inputCount) :
    ∃ index : Fin inputCount, ¬ HistoryQueries index history := by
  by_contra noMissing
  push Not at noMissing
  have allQueried : queriedIndices history = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro index
    exact (mem_queriedIndices_iff history).mpr (noMissing index)
  have cardBound := queriedIndices_card_le_length history
  rw [allQueried] at cardBound
  simp only [Finset.card_fin] at cardBound
  omega

/-- 同一策略在两个输入上的有限步历史相同。 -/
theorem historyAfter_eq_of_history_consistent
    (strategy : QueryStrategy inputCount) (values other : Fin inputCount → Bool)
    (steps : Nat)
    (consistent : strategy.HistoryConsistent (allFalse inputCount)
      (strategy.historyAfter values steps))
    (otherConsistent : strategy.HistoryConsistent other
      (strategy.historyAfter values steps)) :
    strategy.historyAfter other steps = strategy.historyAfter values steps := by
  induction steps with
  | zero => rfl
  | succ steps inductionHypothesis =>
      obtain ⟨currentCorrect, previousConsistent⟩ := consistent
      obtain ⟨otherCurrentCorrect, otherPreviousConsistent⟩ := otherConsistent
      have previousEquality := inductionHypothesis previousConsistent otherPreviousConsistent
      simp only [historyAfter]
      rw [previousEquality]
      have answerEquality :
          other (strategy.query (strategy.historyAfter values steps)) =
            values (strategy.query (strategy.historyAfter values steps)) :=
        otherCurrentCorrect.symm
      rw [answerEquality]

/-- 历史长度等于执行步数。 -/
theorem historyAfter_length (strategy : QueryStrategy inputCount)
    (values : Fin inputCount → Bool) (steps : Nat) :
    (strategy.historyAfter values steps).length = steps := by
  induction steps with
  | zero => rfl
  | succ steps inductionHypothesis =>
      change ((strategy.query (strategy.historyAfter values steps),
        values (strategy.query (strategy.historyAfter values steps))) ::
          strategy.historyAfter values steps).length = steps + 1
      simp only [List.length_cons]
      rw [inductionHypothesis]

/-- 实际执行历史总是与输入一致。 -/
theorem historyAfter_consistent (strategy : QueryStrategy inputCount)
    (values : Fin inputCount → Bool) (steps : Nat) :
    strategy.HistoryConsistent values (strategy.historyAfter values steps) := by
  induction steps with
  | zero => exact True.intro
  | succ steps inductionHypothesis =>
      exact ⟨rfl, inductionHypothesis⟩

/-- n 位 OR。 -/
def orFunction (values : Fin inputCount → Bool) : Bool :=
  decide (∃ index, values index = true)

@[simp] theorem orFunction_allFalse (inputCount : Nat) :
    orFunction (allFalse inputCount) = false := by
  simp [orFunction, allFalse]

@[simp] theorem orFunction_singleTrue (index : Fin inputCount) :
    orFunction (singleTrue index) = true := by
  simp [orFunction]
  exact ⟨index, singleTrue_same index⟩

/-- 少于 `n` 次确定性查询不能正确计算 OR。 -/
theorem or_requires_at_least_inputCount_queries
    (strategy : QueryStrategy inputCount) {steps : Nat}
    (short : steps < inputCount)
    (correct : ∀ values,
      strategy.answer (strategy.historyAfter values steps) = orFunction values) :
    False := by
  have lengthShort : (strategy.historyAfter (allFalse inputCount) steps).length <
      inputCount := by
    rw [strategy.historyAfter_length]
    exact short
  obtain ⟨index, notQueried⟩ := exists_not_queried_of_length_lt_inputCount
    (strategy.historyAfter (allFalse inputCount) steps) lengthShort
  have allFalseConsistent := strategy.historyAfter_consistent (allFalse inputCount) steps
  have singleTrueConsistent := historyConsistent_singleTrue_of_not_queried
    strategy index (strategy.historyAfter (allFalse inputCount) steps)
    allFalseConsistent notQueried
  have historyEquality := strategy.historyAfter_eq_of_history_consistent
    (allFalse inputCount) (singleTrue index) steps
    allFalseConsistent singleTrueConsistent
  have falseAnswer := correct (allFalse inputCount)
  have trueAnswer := correct (singleTrue index)
  rw [historyEquality] at trueAnswer
  simp only [orFunction_allFalse, orFunction_singleTrue] at falseAnswer trueAnswer
  rw [falseAnswer] at trueAnswer
  exact Bool.false_ne_true trueAnswer

end QueryStrategy

end DeltaCircuit.QueryComplexity
