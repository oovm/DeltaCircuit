/-
# 两方通信

把输入切成两半 `x = (x_A, x_B)`，分别放在 Alice 与 Bob 两台机器上。
通信复杂度只允许 Alice 向 Bob 发送 `count` 个比特。

DeltaCircuit 编译规则（单边扰动）：

* 只改 Alice 的输入，`perturbation = (t_A, 0)`；
* Alice 本地可以跑任意多混合门；
* Bob 能否区分两个输入，完全取决于跨网线的 `count` 个 `Δ` 比特是否为零。

本文件用二元组的积构造把布尔双线语义提升到两方输入。
-/
import DeltaCircuit.CircuitDAG
import DeltaCircuitBooleanComplexity.Basic

namespace DeltaCircuit.CommunicationComplexity

open DeltaCircuit
open DeltaCircuit.BooleanComplexity

/-- 把任意双线语义逐分量提升到二元组。 -/
def productSpecification {Value Delta : Type*}
    (specification : GateSpecification Value Delta) :
    GateSpecification (Value × Value) (Delta × Delta) where
  semanticEquivalence := fun left right =>
    specification.semanticEquivalence left.1 right.1 ∧
      specification.semanticEquivalence left.2 right.2
  semanticEquivalence_refl := fun x =>
    ⟨specification.semanticEquivalence_refl x.1,
      specification.semanticEquivalence_refl x.2⟩
  semanticEquivalence_symm := fun h =>
    ⟨specification.semanticEquivalence_symm h.1,
      specification.semanticEquivalence_symm h.2⟩
  semanticEquivalence_trans := fun h₁ h₂ =>
    ⟨specification.semanticEquivalence_trans h₁.1 h₂.1,
      specification.semanticEquivalence_trans h₁.2 h₂.2⟩
  perturbValue := fun x t =>
    (specification.perturbValue x.1 t.1, specification.perturbValue x.2 t.2)
  zeroValue := (specification.zeroValue, specification.zeroValue)
  perturbValue_zero := by
    intro x
    simp [specification.perturbValue_zero]
  zeroValue_perturb := by
    intro t
    simp [specification.zeroValue_perturb]
  perturbValue_comm := by
    intro x t
    simp [specification.perturbValue_comm]
  perturbValue_assoc := by
    intro x first second
    simp [specification.perturbValue_assoc]
  addDelta := fun left right =>
    (specification.addDelta left.1 right.1, specification.addDelta left.2 right.2)
  zeroDelta := (specification.zeroDelta, specification.zeroDelta)
  addDelta_zero := by
    intro delta
    simp [specification.addDelta_zero]
  zeroDelta_add := by
    intro delta
    simp [specification.zeroDelta_add]
  addDelta_comm := by
    intro left right
    simp [specification.addDelta_comm]
  addDelta_assoc := by
    intro first second third
    simp [specification.addDelta_assoc]

/-- 两方布尔输入的双线语义。 -/
def twoPartySpecification : GateSpecification (Bool × Bool) (Bool × Bool) :=
  productSpecification booleanSpecification

/-- 单边扰动：只改 Alice 的输入，Bob 的输入保持零扰动。 -/
def oneSidedPerturbation (alicePerturbation : Bool) : Bool × Bool :=
  (alicePerturbation, false)

/-- 跨网线发送的 `count` 个比特。 -/
abbrev Message (count : Nat) := Fin count → Bool

end DeltaCircuit.CommunicationComplexity
