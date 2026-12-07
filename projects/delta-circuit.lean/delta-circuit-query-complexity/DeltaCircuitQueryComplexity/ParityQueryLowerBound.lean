/-
# PARITY 的确定性查询下界

复用 OR 下界中的“漏查点不可见”轨迹引理。
PARITY 与 OR 的区别只在最后一步：翻转任意漏查位置都会翻转 PARITY，
而不是只把全 false 输入变成单点 true。
-/
import DeltaCircuitQueryComplexity.OrQueryLowerBound

namespace DeltaCircuit.QueryComplexity

open DeltaCircuit.BooleanComplexity

/-- 少于 `n` 次确定性查询不能正确计算 PARITY。 -/
theorem parity_requires_at_least_inputCount_queries
    (strategy : QueryStrategy inputCount) {steps : Nat}
    (short : steps < inputCount)
    (correct : ∀ values,
      strategy.answer (strategy.historyAfter values steps) = parity inputCount values) :
    False := by
  have lengthShort : (strategy.historyAfter (allFalse inputCount) steps).length <
      inputCount := by
    rw [strategy.historyAfter_length]
    exact short
  obtain ⟨index, notQueried⟩ := QueryStrategy.exists_not_queried_of_length_lt_inputCount
    (strategy.historyAfter (allFalse inputCount) steps) lengthShort
  have allFalseConsistent := strategy.historyAfter_consistent (allFalse inputCount) steps
  have singleTrueConsistent := QueryStrategy.historyConsistent_singleTrue_of_not_queried
    strategy index (strategy.historyAfter (allFalse inputCount) steps)
    allFalseConsistent notQueried
  have historyEquality := strategy.historyAfter_eq_of_history_consistent
    (allFalse inputCount) (singleTrue index) steps
    allFalseConsistent singleTrueConsistent
  have falseAnswer := correct (allFalse inputCount)
  have trueAnswer := correct (singleTrue index)
  rw [historyEquality] at trueAnswer
  have parityChanged := parity_flip inputCount (allFalse inputCount) index
  have singleTrueEq : singleTrue index = flipInput (allFalse inputCount) index := rfl
  rw [singleTrueEq] at trueAnswer
  rw [falseAnswer] at trueAnswer
  rw [parityChanged] at trueAnswer
  cases parity inputCount (allFalse inputCount) <;> simp at trueAnswer

end DeltaCircuit.QueryComplexity
