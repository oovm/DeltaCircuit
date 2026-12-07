/-
# 流式 equality 的寄存器空间下界

算法先处理 Alice 的 `n` 比特，得到 `S` 比特状态；
Bob 再根据该状态与自己的输入给出 equality 答案。

若两个不同的 Alice 输入到达同一状态，取 Bob 输入为其中一个，
协议必须同时输出 true 与 false。因此 Alice 状态映射是单射，
结合 `2^S` 个状态的上界得到 `n ≤ S`。
-/
import DeltaCircuitSpaceTime.RegisterMachine

namespace DeltaCircuit.SpaceTime

/-- Alice 阶段结束后只把寄存器状态交给 Bob 的 equality 判定器。 -/
structure StreamingEqualityDecider (inputCount width : Nat) where
  aliceState : (Fin inputCount → Bool) → RegisterState width
  bobOutput : RegisterState width → (Fin inputCount → Bool) → Bool
  correct : ∀ alice bob, bobOutput (aliceState alice) bob = decide (alice = bob)

namespace StreamingEqualityDecider

variable {inputCount width : Nat}

/-- 不同 Alice 输入必须到达不同状态。 -/
theorem aliceState_injective (decider : StreamingEqualityDecider inputCount width) :
    Function.Injective decider.aliceState := by
  intro left right sameState
  by_contra different
  have leftCorrect := decider.correct left left
  have rightCorrect := decider.correct right left
  have leftEqual : decide (left = left) = true := by simp
  rw [leftEqual] at leftCorrect
  have rightDifferent : right ≠ left := fun equality => different equality.symm
  have rightFalse : decide (right = left) = false := by simp [rightDifferent]
  rw [rightFalse] at rightCorrect
  rw [sameState] at leftCorrect
  rw [leftCorrect] at rightCorrect
  exact Bool.noConfusion rightCorrect

/-- 流式 equality 的空间下界 `n ≤ S`。 -/
theorem width_lower_bound (decider : StreamingEqualityDecider inputCount width) :
    inputCount ≤ width := by
  have injective := decider.aliceState_injective
  have cardinality := Fintype.card_le_of_injective decider.aliceState injective
  have powerBound : 2 ^ inputCount ≤ 2 ^ width := by
    simpa only [Fintype.card_pi_const, Fintype.card_bool] using cardinality
  exact (Nat.pow_le_pow_iff_right (by decide)).mp powerBound

end StreamingEqualityDecider

end DeltaCircuit.SpaceTime
