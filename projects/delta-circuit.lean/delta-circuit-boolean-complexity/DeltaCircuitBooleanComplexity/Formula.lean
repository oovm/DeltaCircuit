/-
# 有界扇入公式的输入依赖

公式是树状电路。与一般 DAG 不同，公式没有共享子电路，因此可以直接对树归纳：

* `inputVariables f` 是公式实际可能读取的输入集合；
* 若两个输入在 `inputVariables f` 上相同，公式的输出就相同；
* 深度为 `d` 的二叉公式至多涉及 `2^(d+1)` 个输入；
* 计算 PARITY 的公式必须涉及全部输入。

最后得到无需渐近记号的显式下界 `n ≤ 2^(depth f + 1)`。
-/
import DeltaCircuitBooleanComplexity.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace DeltaCircuit.BooleanComplexity

/-- 二输入布尔公式，NOT 的扇入为一，其余门扇入为二。 -/
inductive Formula (inputCount : Nat) where
  | input (index : Fin inputCount)
  | not (formula : Formula inputCount)
  | and (left right : Formula inputCount)
  | or (left right : Formula inputCount)
  | xor (left right : Formula inputCount)

namespace Formula

variable {inputCount : Nat}

/-- 公式的布尔求值。 -/
def evaluate : Formula inputCount → (Fin inputCount → Bool) → Bool
  | .input index, values => values index
  | .not formula, values => !(formula.evaluate values)
  | .and left right, values => left.evaluate values && right.evaluate values
  | .or left right, values => left.evaluate values || right.evaluate values
  | .xor left right, values => left.evaluate values != right.evaluate values

/-- 公式语法中出现的全部输入。 -/
def inputVariables : Formula inputCount → Finset (Fin inputCount)
  | .input index => {index}
  | .not formula => formula.inputVariables
  | .and left right => left.inputVariables ∪ right.inputVariables
  | .or left right => left.inputVariables ∪ right.inputVariables
  | .xor left right => left.inputVariables ∪ right.inputVariables

/-- 公式深度：输入为零，NOT 不增加深度，二元门增加一层。 -/
def depth : Formula inputCount → Nat
  | .input _ => 0
  | .not formula => formula.depth
  | .and left right => 1 + max left.depth right.depth
  | .or left right => 1 + max left.depth right.depth
  | .xor left right => 1 + max left.depth right.depth

/-- 两个输入在指定输入集合上一致。 -/
def AgreeOn (values other : Fin inputCount → Bool)
    (indices : Finset (Fin inputCount)) : Prop :=
  ∀ index ∈ indices, values index = other index

/-- 公式只依赖 `inputVariables` 中的输入。 -/
theorem evaluate_congr (formula : Formula inputCount)
    {values other : Fin inputCount → Bool}
    (agreement : AgreeOn values other formula.inputVariables) :
    formula.evaluate values = formula.evaluate other := by
  induction formula with
  | input index =>
      exact agreement index (Finset.mem_singleton_self index)
  | not formula inductionHypothesis =>
      exact congrArg Bool.not (inductionHypothesis agreement)
  | and left right leftHypothesis rightHypothesis =>
      have leftAgreement : AgreeOn values other left.inputVariables := by
        intro index member
        exact agreement index (Finset.mem_union_left right.inputVariables member)
      have rightAgreement : AgreeOn values other right.inputVariables := by
        intro index member
        exact agreement index (Finset.mem_union_right left.inputVariables member)
      simp only [evaluate, leftHypothesis leftAgreement, rightHypothesis rightAgreement]
  | or left right leftHypothesis rightHypothesis =>
      have leftAgreement : AgreeOn values other left.inputVariables := by
        intro index member
        exact agreement index (Finset.mem_union_left right.inputVariables member)
      have rightAgreement : AgreeOn values other right.inputVariables := by
        intro index member
        exact agreement index (Finset.mem_union_right left.inputVariables member)
      simp only [evaluate, leftHypothesis leftAgreement, rightHypothesis rightAgreement]
  | xor left right leftHypothesis rightHypothesis =>
      have leftAgreement : AgreeOn values other left.inputVariables := by
        intro index member
        exact agreement index (Finset.mem_union_left right.inputVariables member)
      have rightAgreement : AgreeOn values other right.inputVariables := by
        intro index member
        exact agreement index (Finset.mem_union_right left.inputVariables member)
      simp only [evaluate, leftHypothesis leftAgreement, rightHypothesis rightAgreement]

/-- 变量数的指数上界，额外留一层以简化二元门的算术。 -/
theorem inputVariables_card_le (formula : Formula inputCount) :
    formula.inputVariables.card ≤ 2 ^ (formula.depth + 1) := by
  induction formula with
  | input index => simp [inputVariables, depth]
  | not formula inductionHypothesis => exact inductionHypothesis
  | and left right leftHypothesis rightHypothesis =>
      exact binary_card_bound left right leftHypothesis rightHypothesis
  | or left right leftHypothesis rightHypothesis =>
      exact binary_card_bound left right leftHypothesis rightHypothesis
  | xor left right leftHypothesis rightHypothesis =>
      exact binary_card_bound left right leftHypothesis rightHypothesis
where
  binary_card_bound (left right : Formula inputCount)
      (leftHypothesis : left.inputVariables.card ≤ 2 ^ (left.depth + 1))
      (rightHypothesis : right.inputVariables.card ≤ 2 ^ (right.depth + 1)) :
      (left.inputVariables ∪ right.inputVariables).card ≤
        2 ^ ((1 + max left.depth right.depth) + 1) := by
    have unionBound : (left.inputVariables ∪ right.inputVariables).card ≤
        left.inputVariables.card + right.inputVariables.card :=
      Finset.card_union_le left.inputVariables right.inputVariables
    have leftPowerBound : 2 ^ (left.depth + 1) ≤
        2 ^ (max left.depth right.depth + 1) := by
      exact Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add_right (Nat.le_max_left _ _) 1)
    have rightPowerBound : 2 ^ (right.depth + 1) ≤
        2 ^ (max left.depth right.depth + 1) := by
      exact Nat.pow_le_pow_right (by decide)
        (Nat.add_le_add_right (Nat.le_max_right _ _) 1)
    have sumBound : left.inputVariables.card + right.inputVariables.card ≤
        2 * 2 ^ (max left.depth right.depth + 1) := by
      omega
    have powerIdentity : 2 ^ ((1 + max left.depth right.depth) + 1) =
        2 * 2 ^ (max left.depth right.depth + 1) := by
      have exponentIdentity : (1 + max left.depth right.depth) + 1 =
          (max left.depth right.depth + 1) + 1 := by omega
      rw [exponentIdentity, Nat.pow_succ]
      omega
    rw [powerIdentity]
    exact le_trans unionBound sumBound

/-- 若公式计算 PARITY，则每个输入都出现在 `inputVariables` 中。 -/
theorem inputVariables_eq_univ_of_computes_parity (formula : Formula inputCount)
    (computes : ∀ values, formula.evaluate values = parity inputCount values) :
    formula.inputVariables = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro index
  by_contra absent
  let values : Fin inputCount → Bool := fun _ => false
  have agreement : AgreeOn values (flipInput values index) formula.inputVariables := by
    intro position member
    have different : position ≠ index := by
      intro equality
      subst equality
      exact absent member
    exact (flipInput_other values different).symm
  have unchanged := formula.evaluate_congr agreement
  have parityChanged := parity_flip inputCount values index
  rw [computes values, computes (flipInput values index), parityChanged] at unchanged
  cases parity inputCount values <;> simp at unchanged

/-- PARITY 公式的显式深度下界。 -/
theorem parity_depth_bound (formula : Formula inputCount)
    (computes : ∀ values, formula.evaluate values = parity inputCount values) :
    inputCount ≤ 2 ^ (formula.depth + 1) := by
  have inputVariablesAll := formula.inputVariables_eq_univ_of_computes_parity computes
  have cardinality := formula.inputVariables_card_le
  rw [inputVariablesAll] at cardinality
  simpa [Finset.card_fin] using cardinality

end Formula

end DeltaCircuit.BooleanComplexity
