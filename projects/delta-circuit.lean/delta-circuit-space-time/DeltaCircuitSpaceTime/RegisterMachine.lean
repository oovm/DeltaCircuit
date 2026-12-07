/-
# 窄寄存器的状态容量

流式/时空计算的第一步不是证明具体的 `T·S` 权衡，而是固定有限状态机模型：

* 每个时钟周期读取一个输入位置（或不读输入）；
* 状态宽度为 `S` 比特，因此至多 `2^S` 个状态；
* 转移只依赖当前状态、当前读到的比特与输入地址。

本文件证明轨迹长度、状态可达集与输入扰动不可见性的公共引理。
具体的回文串/排序下界可在该模型上继续做割集计数。
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

namespace DeltaCircuit.SpaceTime

/-- `S` 比特寄存器。 -/
abbrev RegisterState (width : Nat) := Fin width → Bool

/-- 只读输入的确定性有限状态转移。`none` 表示本步不读取输入。 -/
structure RegisterMachine (inputCount width : Nat) where
  initial : RegisterState width
  readAddress : Nat → Option (Fin inputCount)
  transition : RegisterState width → Option Bool → RegisterState width

namespace RegisterMachine

variable {inputCount width : Nat}

/-- 每一步实际读到的输入比特。 -/
def observedBit (machine : RegisterMachine inputCount width)
    (values : Fin inputCount → Bool) (step : Nat) : Option Bool :=
  (machine.readAddress step).map values

/-- 执行 `steps` 步后的状态。 -/
def stateAfter (machine : RegisterMachine inputCount width)
    (values : Fin inputCount → Bool) : Nat → RegisterState width
  | 0 => machine.initial
  | step + 1 =>
      machine.transition
        (machine.stateAfter values step)
        (machine.observedBit values step)

/-- 截至 `steps` 步出现过的状态。 -/
def reachedStates (machine : RegisterMachine inputCount width)
    (values : Fin inputCount → Bool) (steps : Nat) :
    Finset (RegisterState width) :=
  Finset.image (machine.stateAfter values) (Finset.range (steps + 1))

theorem stateAfter_mem_reachedStates (machine : RegisterMachine inputCount width)
    (values : Fin inputCount → Bool) (steps : Nat) :
    machine.stateAfter values steps ∈ machine.reachedStates values steps := by
  apply Finset.mem_image.mpr
  exact ⟨steps, Finset.mem_range.mpr (Nat.lt_succ_self steps), rfl⟩

theorem reachedStates_card_le (machine : RegisterMachine inputCount width)
    (values : Fin inputCount → Bool) (steps : Nat) :
    (machine.reachedStates values steps).card ≤ 2 ^ width := by
  have subset : machine.reachedStates values steps ⊆ Finset.univ := fun _ _ =>
    Finset.mem_univ _
  have cardinality := Finset.card_le_card subset
  calc
    (machine.reachedStates values steps).card ≤ (Finset.univ : Finset (RegisterState width)).card :=
      cardinality
    _ = 2 ^ width := by simp

/-- 若两条输入在每一步被读取的位置上相同，则状态轨迹完全相同。 -/
theorem stateAfter_eq_of_observations_equal
    (machine : RegisterMachine inputCount width)
    (values other : Fin inputCount → Bool) (steps : Nat)
    (observations : ∀ step < steps,
      machine.observedBit values step = machine.observedBit other step) :
    machine.stateAfter values steps = machine.stateAfter other steps := by
  induction steps with
  | zero => rfl
  | succ steps inductionHypothesis =>
      have previousEquality := inductionHypothesis (fun step less =>
        observations step (Nat.lt_succ_of_lt less))
      simp only [stateAfter]
      rw [previousEquality]
      rw [observations steps (Nat.lt_succ_self steps)]

end RegisterMachine

end DeltaCircuit.SpaceTime
