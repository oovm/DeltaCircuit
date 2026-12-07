/-
# 扰动与双线语义

DeltaCircuit 的统一语义只需要两件事：

* 值域 `Value` 上的扰动 `x ↦ x ⊕ t`；
* 扰动域 `Delta` 上的可加结构。

布尔方向取 `Value = Delta = Bool`、`⊕ = XOR`；代数方向取环上的加法；
量子方向取振幅向量的加法。具体运算不写死在基库里，而是由 `GateSpecification`
显式携带，这样同一套 DAG / 双线编译定理可以被所有方向直接复用。
-/
import Mathlib.Tactic.TypeStar

namespace DeltaCircuit

/-- 双线语义参数：值语义等价、值域扰动、扰动域加法。 -/
structure GateSpecification (Value Delta : Type*) where
  /-- 值语义等价关系，例如布尔函数的外延相等。 -/
  semanticEquivalence : Value → Value → Prop
  semanticEquivalence_refl : ∀ x, semanticEquivalence x x
  semanticEquivalence_symm : ∀ {x y}, semanticEquivalence x y → semanticEquivalence y x
  semanticEquivalence_trans : ∀ {x y z},
    semanticEquivalence x y → semanticEquivalence y z → semanticEquivalence x z
  /-- 值域扰动：`perturbValue x t` 表示把输入 `x` 改成 `x ⊕ t`。 -/
  perturbValue : Value → Value → Value
  zeroValue : Value
  perturbValue_zero : ∀ x, perturbValue x zeroValue = x
  zeroValue_perturb : ∀ t, perturbValue zeroValue t = t
  perturbValue_comm : ∀ x t, perturbValue x t = perturbValue t x
  perturbValue_assoc : ∀ x t s,
    perturbValue (perturbValue x t) s = perturbValue x (perturbValue t s)
  /-- 扰动域加法：布尔方向是 XOR，代数方向是 `+`。 -/
  addDelta : Delta → Delta → Delta
  zeroDelta : Delta
  addDelta_zero : ∀ d, addDelta d zeroDelta = d
  zeroDelta_add : ∀ d, addDelta zeroDelta d = d
  addDelta_comm : ∀ d₁ d₂, addDelta d₁ d₂ = addDelta d₂ d₁
  addDelta_assoc : ∀ d₁ d₂ d₃,
    addDelta (addDelta d₁ d₂) d₃ = addDelta d₁ (addDelta d₂ d₃)

namespace GateSpecification

variable {Value Delta : Type*} (specification : GateSpecification Value Delta)

theorem semanticEquivalence_isEquivalence : Equivalence specification.semanticEquivalence :=
  ⟨specification.semanticEquivalence_refl,
    specification.semanticEquivalence_symm,
    specification.semanticEquivalence_trans⟩

end GateSpecification

/-- 双线轨道：编译后每根线携带原值 `value` 与扰动 `delta`。 -/
structure DualRail (Value Delta : Type*) where
  value : Value
  delta : Delta

/-- 电路对值语义等价是同余的：等价输入给出等价输出。 -/
def RespectsEquivalence (specification : GateSpecification Value Delta) (f : Value → Value) : Prop :=
  ∀ {x y : Value}, specification.semanticEquivalence x y →
    specification.semanticEquivalence (f x) (f y)

theorem respectsEquivalence_id (specification : GateSpecification Value Delta) :
    RespectsEquivalence specification id :=
  fun {_ _} h => h

theorem respectsEquivalence_comp {specification : GateSpecification Value Delta}
    {f g : Value → Value}
    (hf : RespectsEquivalence specification f) (hg : RespectsEquivalence specification g) :
    RespectsEquivalence specification (f ∘ g) :=
  fun {_ _} h => hf (hg h)

/-- 电路与单个扰动 `t` 可交换：先扰动输入再算，等于先算再扰动输出。 -/
def CommutesWithPerturbation (specification : GateSpecification Value Delta)
    (f : Value → Value) (t : Value) : Prop :=
  ∀ x, f (specification.perturbValue x t) = specification.perturbValue (f x) t

end DeltaCircuit
