/-
# 代数门

代数方向在交换环 `R` 上工作：

* 加法是透明门，`Δ(x + y) = Δx + Δy`；
* 乘法是混合门，`Δ(xy) = x·Δy + y·Δx + Δx·Δy`。

乘法的扰动项就是乘积法则；混合门读取原值 `x, y`，因此可以把输入扰动放大。
-/
import DeltaCircuit.CircuitDAG
import DeltaCircuit.DualRailCompiler
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace DeltaCircuit.AlgebraicComplexity

open DeltaCircuit

/-- 交换环上的双线语义：值等价是命题相等，值扰动与扰动加法都是 `+`。 -/
def ringSpecification (R : Type*) [CommRing R] : GateSpecification R R where
  semanticEquivalence := Eq
  semanticEquivalence_refl := fun _ => rfl
  semanticEquivalence_symm := fun h => h.symm
  semanticEquivalence_trans := fun h₁ h₂ => h₁.trans h₂
  perturbValue := fun x t => x + t
  zeroValue := 0
  perturbValue_zero := fun x => add_zero x
  zeroValue_perturb := fun t => zero_add t
  perturbValue_comm := fun x t => add_comm x t
  perturbValue_assoc := fun x t s => add_assoc x t s
  addDelta := fun a b => a + b
  zeroDelta := 0
  addDelta_zero := fun d => add_zero d
  zeroDelta_add := fun d => zero_add d
  addDelta_comm := fun a b => add_comm a b
  addDelta_assoc := fun a b c => add_assoc a b c

/-- 代数加法：透明门。 -/
def addGate (R : Type*) [CommRing R] : Gate R R (ringSpecification R) :=
  .transparent 2
    { evaluate := fun values => values 0 + values 1
      deltaEvaluate := fun deltas => deltas 0 + deltas 1
      deltaEvaluate_zero := by
        simp only [ringSpecification]
        exact add_zero 0
      deltaEvaluate_add := by
        intro d₁ d₂
        simp only [ringSpecification]
        abel }

/-- 代数乘法：混合门，扰动项是乘积法则。 -/
def multiplyGate (R : Type*) [CommRing R] : Gate R R (ringSpecification R) :=
  .mixing 2
    { evaluate := fun values => values 0 * values 1
      deltaEvaluate := fun values deltas =>
        values 0 * deltas 1 + values 1 * deltas 0 + deltas 0 * deltas 1 }

theorem addGate_transparent (R : Type*) [CommRing R] :
    (addGate R).IsTransparent := by
  simp [addGate, Gate.IsTransparent]

theorem multiplyGate_not_transparent (R : Type*) [CommRing R] :
    ¬ (multiplyGate R).IsTransparent := by
  simp [multiplyGate, Gate.IsTransparent]

/-- 乘法双线响应的代数恒等式：`(x+dx)(y+dy) - xy` 的展开。 -/
theorem multiply_perturbation_expansion (R : Type*) [CommRing R]
    (x y dx dy : R) :
    (x + dx) * (y + dy) =
      x * y + (x * dy + y * dx + dx * dy) := by
  ring

/-- 一阶 Leibniz 部分与二阶混合项可以分离。 -/
theorem multiply_first_order_and_cross_term (R : Type*) [CommRing R]
    (x y dx dy : R) :
    x * dy + y * dx + dx * dy =
      (x * dy + y * dx) + dx * dy := by
  abel

end DeltaCircuit.AlgebraicComplexity
