import DeltaCircuitInteractive.PCPViewRound

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset Cloud

variable {P : Type} {d q t : ℕ}

/-- Pay for regularization, both endpoint samples, the second moment
and the return to the fixed alphabet before choosing the path length. -/
def overhead (q : ℕ) := 1728 * (1088 * loss q 68 8)

theorem overhead_pos (q : ℕ) [NeZero q] : 0 < overhead q := by
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  unfold overhead loss
  exact Nat.mul_pos (by decide) (Nat.mul_pos (by decide)
    (Nat.mul_pos (pow_pos (Nat.mul_pos (by decide) (pow_pos hq _)) _) (by omega)))

private theorem pay {V R : Type} [Fintype R] {q a b : ℕ} [NeZero q]
    (F : Instance V R 512)
    (gap : Far F (min ((2*overhead q+1)*a) (overhead q*b*1088))
      (1728*(overhead q*b*1088*loss q 68 8))) :
    Far F (min (2*a) b) (overhead q*b) := by
  have left : overhead q * min (2*a) b ≤ (2*overhead q+1)*a := by
    nlinarith only [Nat.mul_le_mul_left (overhead q) (min_le_left (2*a) b), Nat.zero_le a]
  have right : overhead q * min (2*a) b ≤ overhead q*b*1088 :=
    (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (Nat.le_mul_of_pos_right _ (by decide))
  intro label
  apply Nat.le_of_mul_le_mul_left _ (overhead_pos q)
  rw [← Nat.mul_assoc]
  refine (Nat.mul_le_mul_right _ (le_min left right)).trans ((gap label).trans_eq ?_)
  unfold overhead
  ring

theorem double_gap {V R : Type} [Fintype V] [Fintype R] [NeZero q] (E : Instance V R q) :
    ∃ F : Instance (RoundVertex R q (2*overhead q)) (RoundLink R q (2*overhead q)) 512,
      (Sat F ↔ Sat E) ∧ ∀ a b, Far E a (overhead q*b) →
        Far F (min (2*a) b) (overhead q*b) := by
  obtain ⟨F, sat, gap⟩ := one_round E (Nat.mul_pos (by decide : 0 < 2) (overhead_pos q))
  exact ⟨F, sat, fun a b far => pay (q := q) F (gap _ _ far)⟩

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
