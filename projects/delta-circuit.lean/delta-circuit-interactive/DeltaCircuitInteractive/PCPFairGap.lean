import DeltaCircuitInteractive.PCPFairCoins

namespace DeltaCircuit.Interactive.PCP.Coins

open BLR Hadamard.Alphabet Finset

variable {X A R : Type} {q m : ℕ}

theorem bit_budget {C n d : ℕ} (h : m ≤ C * n^d) :
    bits m ≤ bits C + d * bits n := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add, Nat.mul_comm d, pow_mul]
  exact h.trans (Nat.mul_le_mul (enough C) (Nat.pow_le_pow_left (enough n) d))

theorem count (m : ℕ) : Fintype.card (Cube (bits m)) = 2^bits m := by simp

variable (P : Strategy X A R q) (e : R ≃ Fin m)

theorem perfect (x : X) (w : A → Bool) :
    (∀ s, (sample P e).verifier.accept x s w = true) ↔
      ∀ r, P.verifier.accept x r w = true := by
  constructor
  · intro ok r
    exact (real P e x r w).symm.trans (ok _)
  · intro ok s
    obtain ⟨r, rfl⟩ := (draw e).symm.surjective s
    cases r with
    | inl i => exact (real P e x i w).trans (ok i)
    | inr i => exact (spare P e x i w).1

variable [Fintype R]

theorem rejection_bound (hm : 0 < m) (x : X) (w : A → Bool) {a b : ℕ}
    (far : a * Fintype.card R ≤ b * P.verifier.rejected x w) :
    a * 2^bits m ≤ 2*b * (sample P e).verifier.rejected x w := by
  rw [Fintype.card_congr e, Fintype.card_fin] at far
  rw [rejected, Nat.mul_assoc]
  refine (Nat.mul_le_mul_left a (tight hm).le).trans ?_
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ far

theorem acceptance_bound (hm : 0 < m) (x : X) (w : A → Bool) {b : ℕ}
    (far : Fintype.card R ≤ b * P.verifier.rejected x w) :
    2*b * (sample P e).verifier.accepted x w ≤ (2*b-1) * 2^bits m := by
  have gap := rejection_bound P e hm x w (a := 1) (b := b) (by simpa using far)
  rw [one_mul] at gap
  have total := congrArg (fun n => 2*b*n) ((sample P e).verifier.partition x w)
  simp only [count, Nat.mul_add] at total
  rw [Nat.sub_mul, one_mul]
  omega

end DeltaCircuit.Interactive.PCP.Coins
