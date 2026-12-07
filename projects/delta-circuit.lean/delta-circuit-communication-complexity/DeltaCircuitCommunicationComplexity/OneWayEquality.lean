/-
# Equality 的单向通信下界

Alice 持有 `x`，Bob 持有 `y`。Alice 只发送一条 `c` 比特消息，
Bob 根据消息和 `y` 输出是否 `x = y`。

若 `c < n`，由鸽巢原理，`send` 必然不是单射。
取 `x₁ ≠ x₂` 且 `send x₁ = send x₂`，再令 Bob 的输入为 `x₁`：
协议必须同时输出 true（对 `(x₁, x₁)`）与 false（对 `(x₂, x₁)`），矛盾。
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators

namespace DeltaCircuit.CommunicationComplexity

/-- Alice 发消息、Bob 本地决定输出的单向 equality 协议。 -/
structure OneWayEqualityProtocol (inputCount messageCount : Nat) where
  send : (Fin inputCount → Bool) → (Fin messageCount → Bool)
  output : (Fin messageCount → Bool) → (Fin inputCount → Bool) → Bool

namespace OneWayEqualityProtocol

variable {inputCount messageCount : Nat}

/-- 协议对所有输入对正确计算 equality。 -/
def Correct (protocol : OneWayEqualityProtocol inputCount messageCount) : Prop :=
  ∀ alice bob, protocol.output (protocol.send alice) bob = decide (alice = bob)

/-- 若 `send` 单射，则消息空间至少与输入空间一样大。 -/
theorem inputCount_le_messageCount_of_send_injective
    (protocol : OneWayEqualityProtocol inputCount messageCount)
    (injectiveSend : Function.Injective protocol.send) :
    inputCount ≤ messageCount := by
  have cardinality := Fintype.card_le_of_injective protocol.send injectiveSend
  have powerBound : 2 ^ inputCount ≤ 2 ^ messageCount := by
    simpa only [Fintype.card_pi_const, Fintype.card_bool] using cardinality
  exact (Nat.pow_le_pow_iff_right (by decide)).mp powerBound

/-- 正确协议的 `send` 必须单射。 -/
theorem send_injective_of_correct
    (protocol : OneWayEqualityProtocol inputCount messageCount)
    (correct : protocol.Correct) : Function.Injective protocol.send := by
  intro left right sameMessage
  by_contra different
  have leftCorrect := correct left left
  have rightCorrect := correct right left
  simp only at leftCorrect
  have rightDifferent : right ≠ left := fun equality => different equality.symm
  have rightShouldBeFalse : decide (right = left) = false := by
    simp [rightDifferent]
  rw [rightShouldBeFalse] at rightCorrect
  rw [sameMessage] at leftCorrect
  rw [leftCorrect] at rightCorrect
  simp only [decide_true] at rightCorrect
  exact Bool.noConfusion rightCorrect

/-- equality 单向通信的显式消息长度下界 `n ≤ c`。 -/
theorem messageCount_lower_bound
    (protocol : OneWayEqualityProtocol inputCount messageCount)
    (correct : protocol.Correct) : inputCount ≤ messageCount :=
  protocol.inputCount_le_messageCount_of_send_injective
    (protocol.send_injective_of_correct correct)

/-- `c < n` 时不存在正确的单向 equality 协议。 -/
theorem impossible_when_messageCount_lt_inputCount
    (protocol : OneWayEqualityProtocol inputCount messageCount)
    (tooShort : messageCount < inputCount) : ¬ protocol.Correct := by
  intro correct
  have bound := protocol.messageCount_lower_bound correct
  omega

end OneWayEqualityProtocol

end DeltaCircuit.CommunicationComplexity
