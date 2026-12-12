import DeltaCircuitInteractive.PCPViewDoubling

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset Cloud

variable {P : Type} {d q t : ℕ}

/-- After one reduction the alphabet stays fixed, even though the finite
types of vertices and checks change at each step. -/
def thresholdDen := overhead 512
def growth := expansionFactor 512 (2*thresholdDen)

theorem threshold_pos : 0 < thresholdDen := overhead_pos 512

theorem rounds {V R : Type} [Fintype V] [Fintype R] (E : Instance V R 512) (i : ℕ) :
    ∃ (X Y : Type) (_fv : Fintype X) (_fr : Fintype Y) (F : Instance X Y 512),
      Fintype.card Y = Fintype.card R * growth^i ∧ (Sat F ↔ Sat E) ∧
      ∀ a b, Far E a (thresholdDen*b) →
        Far F (min (2^i*a) b) (thresholdDen*b) := by
  induction i with
  | zero =>
    refine ⟨V, R, inferInstance, inferInstance, E, by simp, Iff.rfl, ?_⟩
    intro a b far label
    rw [pow_zero, one_mul]
    exact (Nat.mul_le_mul_right _ (min_le_left a b)).trans (far label)
  | succ i ih =>
    obtain ⟨X, Y, fv, fr, F, count, sat, gap⟩ := ih
    obtain ⟨H, eq, boost⟩ := double_gap F
    refine ⟨_, _, inferInstance, inferInstance, H, ?_, eq.trans sat, ?_⟩
    · rw [round_size, count, pow_succ, Nat.mul_assoc]
      rfl
    · intro a b far
      have capped : min (2 * min (2^i*a) b) b = min (2^(i+1)*a) b := by
        rw [pow_succ', Nat.mul_assoc]
        omega
      rw [← capped]
      exact boost _ _ (gap a b far)

theorem reach_threshold {V R : Type} [Fintype V] [Fintype R]
    (E : Instance V R 512) {b i : ℕ} (pos : 0 < b) (enough : b ≤ 2^i) :
    ∃ (X Y : Type) (_fv : Fintype X) (_fr : Fintype Y) (F : Instance X Y 512),
      Fintype.card Y = Fintype.card R * growth^i ∧ (Sat F ↔ Sat E) ∧
      (Far E 1 b → Far F 1 thresholdDen) := by
  obtain ⟨X, Y, fv, fr, F, count, sat, gap⟩ := rounds E i
  refine ⟨X, Y, fv, fr, F, count, sat, fun h label => ?_⟩
  have source : Far E 1 (thresholdDen*b) := by
    intro a
    exact (h a).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ threshold_pos))
  have bound := gap 1 b source label
  rw [Nat.mul_one, min_eq_right enough] at bound
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm b thresholdDen]
  exact bound

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
