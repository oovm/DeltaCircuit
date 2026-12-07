/-
# 寄存器与分层电路

时空方向把第 `k` 个时钟周期的内存状态编译成 `(Mem_k, dMem_k)`。
内存宽度为 `width`，每个地址存一比特；扰动按地址逐点 XOR 传播。

关键直觉：只要 CPU 没有把指针挪到被扰动的那一块输入上，`dMem` 就一直静默；
一旦读到，变化信息就被限制在 `width` 比特的寄存器里。
-/
import DeltaCircuit.CircuitDAG
import DeltaCircuit.DualRailCompiler

namespace DeltaCircuit.SpaceTime

open DeltaCircuit

/-- 宽度为 `width` 的布尔寄存器。 -/
abbrev Register (width : Nat) := Fin width → Bool

/-- 寄存器的双线语义：逐地址 XOR 扰动。 -/
def registerSpecification (width : Nat) :
    GateSpecification (Register width) (Register width) where
  semanticEquivalence := fun left right => ∀ address, left address = right address
  semanticEquivalence_refl := fun _ _ => rfl
  semanticEquivalence_symm := fun h address => (h address).symm
  semanticEquivalence_trans := fun h₁ h₂ address => (h₁ address).trans (h₂ address)
  perturbValue := fun memory perturbation address => memory address != perturbation address
  zeroValue := fun _ => false
  perturbValue_zero := by
    intro memory
    funext address
    cases memory address <;> rfl
  zeroValue_perturb := by
    intro perturbation
    funext address
    cases perturbation address <;> rfl
  perturbValue_comm := by
    intro memory perturbation
    funext address
    cases memory address <;> cases perturbation address <;> rfl
  perturbValue_assoc := by
    intro memory first second
    funext address
    simp only
    cases memory address <;> cases first address <;> cases second address <;> rfl
  addDelta := fun left right address => left address != right address
  zeroDelta := fun _ => false
  addDelta_zero := by
    intro delta
    funext address
    cases delta address <;> rfl
  zeroDelta_add := by
    intro delta
    funext address
    cases delta address <;> rfl
  addDelta_comm := by
    intro left right
    funext address
    cases left address <;> cases right address <;> rfl
  addDelta_assoc := by
    intro first second third
    funext address
    simp only
    cases first address <;> cases second address <;> cases third address <;> rfl

/-- 在指定地址上注入一位扰动。 -/
def injectPerturbation (width : Nat) (address : Fin width) :
    Register width :=
  fun index => decide (index = address)

end DeltaCircuit.SpaceTime
