/-
# 有界扇入电路的光锥

本文件允许 DAG 式的线复用，而不是公式树。每层的每个门读取上一层的两根线，
因此深度为 `d` 的输出最多通过 `2^d` 个输入位置影响计算。

与公式情形相同，若输出计算 PARITY，它必须依赖全部输入，
于是得到 `n ≤ 2^d`。这也是 `NC⁰` 输出的局部性上界。
-/
import DeltaCircuitBooleanComplexity.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace DeltaCircuit.BooleanComplexity

/-- 按层组织的二输入布尔电路，允许任意复用 pervious 层的线。 -/
inductive LayeredCircuit (inputCount : Nat) : (depth width : Nat) → Type where
  | inputs : LayeredCircuit inputCount 0 inputCount
  | layer {depth previousWidth : Nat}
      (previous : LayeredCircuit inputCount depth previousWidth)
      (width : Nat)
      (left right : Fin width → Fin previousWidth)
      (operation : Fin width → Bool → Bool → Bool) :
      LayeredCircuit inputCount (depth + 1) width

namespace LayeredCircuit

variable {inputCount : Nat}

/-- 对给定输入求某一层全部线的值。 -/
def evaluate : {depth width : Nat} → LayeredCircuit inputCount depth width →
    (Fin inputCount → Bool) → Fin width → Bool
  | 0, _, .inputs, values => values
  | _ + 1, _, .layer previous width left right operation, values =>
      fun index =>
        operation index
          (evaluate previous values (left index))
          (evaluate previous values (right index))

/-- 一个输出的输入光锥。 -/
def inputCone : {depth width : Nat} → LayeredCircuit inputCount depth width →
    Fin width → Finset (Fin inputCount)
  | 0, _, .inputs, output => {output}
  | _ + 1, _, .layer previous width left right _, output =>
      inputCone previous (left output) ∪ inputCone previous (right output)

/-- 两个完整输入在指定集合上一致。 -/
def AgreeOn (values other : Fin inputCount → Bool)
    (indices : Finset (Fin inputCount)) : Prop :=
  ∀ index ∈ indices, values index = other index

/-- 光锥外的输入不影响该输出。 -/
theorem evaluate_congr {depth width : Nat}
    (circuit : LayeredCircuit inputCount depth width)
    (output : Fin width) {values other : Fin inputCount → Bool}
    (agreement : AgreeOn values other (circuit.inputCone output)) :
    circuit.evaluate values output = circuit.evaluate other output := by
  induction circuit with
  | inputs =>
      exact agreement output (Finset.mem_singleton_self output)
  | layer previous width left right operation inductionHypothesis =>
      have leftAgreement : AgreeOn values other
          (previous.inputCone (left output)) := by
        intro index member
        exact agreement index (Finset.mem_union_left _ member)
      have rightAgreement : AgreeOn values other
          (previous.inputCone (right output)) := by
        intro index member
        exact agreement index (Finset.mem_union_right _ member)
      have leftHypothesis := inductionHypothesis (left output) leftAgreement
      have rightHypothesis := inductionHypothesis (right output) rightAgreement
      simp only [evaluate]
      rw [leftHypothesis, rightHypothesis]

/-- 光锥大小至多 `2^depth`。 -/
theorem inputCone_card_le_pow_depth {depth width : Nat}
    (circuit : LayeredCircuit inputCount depth width) (output : Fin width) :
    (circuit.inputCone output).card ≤ 2 ^ depth := by
  induction circuit with
  | inputs => simp [inputCone]
  | layer previous width left right operation inductionHypothesis =>
      simp only [inputCone]
      rw [Nat.pow_succ]
      have unionBound := Finset.card_union_le
        (previous.inputCone (left output)) (previous.inputCone (right output))
      have leftBound := inductionHypothesis (left output)
      have rightBound := inductionHypothesis (right output)
      omega

/-- 若输出计算 PARITY，其光锥覆盖全部输入。 -/
theorem inputCone_eq_univ_of_computes_parity {depth width : Nat}
    (circuit : LayeredCircuit inputCount depth width) (output : Fin width)
    (computes : ∀ values, circuit.evaluate values output = parity inputCount values) :
    circuit.inputCone output = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro index
  by_contra absent
  let values : Fin inputCount → Bool := fun _ => false
  have agreement : AgreeOn values (flipInput values index) (circuit.inputCone output) := by
    intro position member
    have different : position ≠ index := by
      intro equality
      subst equality
      exact absent member
    exact (flipInput_other values different).symm
  have unchanged := circuit.evaluate_congr output agreement
  have parityChanged := parity_flip inputCount values index
  rw [computes values, computes (flipInput values index), parityChanged] at unchanged
  cases parity inputCount values <;> simp at unchanged

/-- PARITY 输出的显式光锥下界 `n ≤ 2^d`。 -/
theorem parity_output_depth_bound {depth width : Nat}
    (circuit : LayeredCircuit inputCount depth width) (output : Fin width)
    (computes : ∀ values, circuit.evaluate values output = parity inputCount values) :
    inputCount ≤ 2 ^ depth := by
  have coneAll := circuit.inputCone_eq_univ_of_computes_parity output computes
  have cardinality := circuit.inputCone_card_le_pow_depth output
  rw [coneAll] at cardinality
  simpa [Finset.card_fin] using cardinality

/-- 当 `n > 2^d` 时，深度 `d` 的二输入分层电路没有输出能计算 PARITY。 -/
theorem parity_not_computed_when_pow_depth_lt_inputCount
    {depth width inputCount : Nat}
    (circuit : LayeredCircuit inputCount depth width)
    (tooManyInputs : 2 ^ depth < inputCount) (output : Fin width) :
    ¬ ∀ values, circuit.evaluate values output = parity inputCount values := by
  intro computes
  have bound := circuit.parity_output_depth_bound output computes
  omega

end LayeredCircuit

end DeltaCircuit.BooleanComplexity
