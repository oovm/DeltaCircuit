import DeltaCircuitInteractive.PCPViewIteration
import DeltaCircuitInteractive.PCPFairCoins

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset Cloud

variable {P : Type} {d q t : ℕ}

open Coins

/-- A fixed expansion repeated for a logarithmic number of rounds is polynomial. -/
theorem logarithmic_growth (K : ℕ) {b : ℕ} (hb : 0 < b) :
    K ^ bits b ≤ (2*b) ^ bits K := by
  calc
    _ ≤ (2 ^ bits K) ^ bits b := Nat.pow_le_pow_left (enough K) _
    _ = (2 ^ bits b) ^ bits K := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left (tight hb).le _

theorem expansion_pos (q : ℕ) {t : ℕ} (ht : 0 < t) : 0 < expansionFactor q t := by
  unfold expansionFactor walkFactor
  dsimp only
  have hw : 0 < 136 * (2 * (t * 68^(3*t)))^2 :=
    Nat.mul_pos (by decide) (pow_pos (Nat.mul_pos (by decide)
      (Nat.mul_pos ht (pow_pos (by decide) _))) _)
  exact Nat.mul_pos (Nat.mul_pos hw (pow_pos (by decide) _)) (by decide)

theorem growth_pos : 0 < growth :=
  expansion_pos 512 (Nat.mul_pos (by decide : 0 < 2) threshold_pos)

theorem polynomial_gap {V R : Type} [Fintype V] [Fintype R] (E : Instance V R 512)
    (nonempty : 0 < Fintype.card R) {b : ℕ} (hb : 0 < b) :
    ∃ (X Y : Type) (_fv : Fintype X) (_fr : Fintype Y) (F : Instance X Y 512),
      0 < Fintype.card Y ∧
      Fintype.card Y ≤ Fintype.card R * (2*b)^bits growth ∧
      (Sat F ↔ Sat E) ∧ (Far E 1 b → Far F 1 thresholdDen) := by
  obtain ⟨X, Y, fv, fr, F, count, sat, sound⟩ :=
    reach_threshold E hb (enough b)
  refine ⟨X, Y, fv, fr, F, ?_, ?_, sat, sound⟩
  · rw [count]
    exact Nat.mul_pos nonempty (pow_pos growth_pos _)
  · rw [count]
    exact Nat.mul_le_mul_left _ (logarithmic_growth growth hb)

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
