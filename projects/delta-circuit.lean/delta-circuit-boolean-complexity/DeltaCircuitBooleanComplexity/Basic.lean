/-
# 布尔门

布尔扰动取 XOR：`perturbValue x t = x != t`。

* NOT、XOR 是透明门，扰动响应只依赖输入扰动；
* AND 是混合门，扰动响应必须读取输入原值。

AND 的扰动公式就是 Leibniz 展开：

`(x ⊕ dx)(y ⊕ dy) = xy ⊕ x·dy ⊕ y·dx ⊕ dx·dy`。
-/
import DeltaCircuit.CircuitDAG
import DeltaCircuit.DualRailCompiler

namespace DeltaCircuit.BooleanComplexity

open DeltaCircuit

/-- 布尔值上的双线语义：值等价是命题相等，扰动加法是 XOR。 -/
def booleanSpecification : GateSpecification Bool Bool where
  semanticEquivalence := Eq
  semanticEquivalence_refl := fun _ => rfl
  semanticEquivalence_symm := fun h => h.symm
  semanticEquivalence_trans := fun h₁ h₂ => h₁.trans h₂
  perturbValue := fun x t => x != t
  zeroValue := false
  perturbValue_zero := by
    intro x
    cases x <;> rfl
  zeroValue_perturb := by
    intro t
    cases t <;> rfl
  perturbValue_comm := by
    intro x t
    cases x <;> cases t <;> rfl
  perturbValue_assoc := by
    intro x t s
    cases x <;> cases t <;> cases s <;> rfl
  addDelta := fun a b => a != b
  zeroDelta := false
  addDelta_zero := by
    intro d
    cases d <;> rfl
  zeroDelta_add := by
    intro d
    cases d <;> rfl
  addDelta_comm := by
    intro a b
    cases a <;> cases b <;> rfl
  addDelta_assoc := by
    intro a b c
    cases a <;> cases b <;> cases c <;> rfl

/-- 布尔 NOT：透明门，`Δ(¬x) = Δx`。 -/
def notGate : Gate Bool Bool booleanSpecification :=
  .transparent 1
    { evaluate := fun values => !(values 0)
      deltaEvaluate := fun deltas => deltas 0
      deltaEvaluate_zero := rfl
      deltaEvaluate_add := by
        intro d₁ d₂
        rfl }

/-- 布尔 XOR：透明门，`Δ(x ⊕ y) = Δx ⊕ Δy`。 -/
def xorGate : Gate Bool Bool booleanSpecification :=
  .transparent 2
    { evaluate := fun values => values 0 != values 1
      deltaEvaluate := fun deltas => deltas 0 != deltas 1
      deltaEvaluate_zero := rfl
      deltaEvaluate_add := by
        intro d₁ d₂
        simp only [booleanSpecification]
        cases d₁ 0 <;> cases d₁ 1 <;> cases d₂ 0 <;> cases d₂ 1 <;> rfl }

/-- 布尔 AND：混合门，扰动响应读取输入原值。 -/
def andGate : Gate Bool Bool booleanSpecification :=
  .mixing 2
    { evaluate := fun values => values 0 && values 1
      deltaEvaluate := fun values deltas =>
        ((values 0 && deltas 1) != (values 1 && deltas 0)) !=
          (deltas 0 && deltas 1) }

theorem notGate_transparent : notGate.IsTransparent := by
  simp [notGate, Gate.IsTransparent]

theorem xorGate_transparent : xorGate.IsTransparent := by
  simp [xorGate, Gate.IsTransparent]

theorem andGate_not_transparent : ¬ andGate.IsTransparent := by
  simp [andGate, Gate.IsTransparent]

/-- 二元布尔门的经典基。`false`/`true` 常数由输入与 NOT/AND 可得。 -/
inductive BinaryBooleanOperation where
  | and
  | or
  | xor
  | nand
  | nor
  | implication
  | reverseImplication
  | equivalence
  | left
  | right
  deriving DecidableEq, Repr

namespace BinaryBooleanOperation

/-- 二元布尔门的真值表。 -/
def evaluate : BinaryBooleanOperation → Bool → Bool → Bool
  | .and, a, b => a && b
  | .or, a, b => a || b
  | .xor, a, b => a != b
  | .nand, a, b => !(a && b)
  | .nor, a, b => !(a || b)
  | .implication, a, b => !a || b
  | .reverseImplication, a, b => a || !b
  | .equivalence, a, b => a == b
  | .left, a, _ => a
  | .right, _, b => b

end BinaryBooleanOperation

end DeltaCircuit.BooleanComplexity
