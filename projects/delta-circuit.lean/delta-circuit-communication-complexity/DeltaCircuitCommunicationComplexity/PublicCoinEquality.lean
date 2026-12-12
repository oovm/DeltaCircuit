import DeltaCircuitCommunicationComplexity.OneWayEquality
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Function.Basic

namespace DeltaCircuit.CommunicationComplexity.PublicCoinEquality

variable {Input : Type*} [DecidableEq Input]

/-- 公开随机种子是一个均匀的四值函数。消息字母表有四个符号。 -/
def send (seed : Input → Fin 4) (a : Input) : Fin 4 := seed a

def accepts (seed : Input → Fin 4) (message : Fin 4) (b : Input) : Bool :=
  decide (message = seed b)

theorem accepts_equal (seed : Input → Fin 4) (a : Input) :
    accepts seed (send seed a) a = true := by simp [accepts, send]

/-- 对不同输入，一个误接受种子和被替换的颜色恰好编码一个任意种子。 -/
private def collisionEquiv (a b : Input) (different : a ≠ b) :
    ({h : Input → Fin 4 // accepts h (send h a) b = true} × Fin 4) ≃ (Input → Fin 4) where
  toFun pair := Function.update pair.1.val a pair.2
  invFun h := ⟨⟨Function.update h a (h b), by simp [accepts, send, Ne.symm different]⟩, h a⟩
  left_inv := by
    rintro ⟨⟨h, collides⟩, color⟩
    have hab : h a = h b := of_decide_eq_true collides
    apply Prod.ext
    · apply Subtype.ext
      funext i
      by_cases point : i = a
      · subst i
        simp [Ne.symm different, hab]
      · simp [point]
    · simp
  right_inv h := by
    funext i
    by_cases point : i = a
    · subst i
      simp
    · simp [point]

/-- 均匀公开种子下，每对不同输入恰有四分之一的种子误接受。 -/
theorem false_accept_count [Fintype Input] (a b : Input) (different : a ≠ b) :
    Fintype.card {h : Input → Fin 4 // accepts h (send h a) b = true} * 4 =
      Fintype.card (Input → Fin 4) := by
  simpa using Fintype.card_congr (collisionEquiv a b different)

/-- 对同一个 n 位任务，并列给出确定性下界与公开随机两比特协议的逐输入误差证书。 -/
theorem deterministic_public_coin_separation (n : Nat) :
    (∀ c (p : OneWayEqualityProtocol n c), p.Correct → n ≤ c) ∧
    (∀ (h : (Fin n → Bool) → Fin 4) a, accepts h (send h a) a = true) ∧
    (∀ a b : Fin n → Bool, a ≠ b →
      Fintype.card {h : (Fin n → Bool) → Fin 4 // accepts h (send h a) b = true} * 4 =
        Fintype.card ((Fin n → Bool) → Fin 4)) :=
  ⟨fun _ p => p.messageCount_lower_bound, accepts_equal, fun a b => false_accept_count a b⟩

end DeltaCircuit.CommunicationComplexity.PublicCoinEquality
