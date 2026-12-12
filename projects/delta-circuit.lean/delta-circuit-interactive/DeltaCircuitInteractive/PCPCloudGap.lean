import DeltaCircuitInteractive.PCPCloudBoundary

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud

open Finset

variable {V R : Type} {d q : ℕ} [Fintype R] {E : Instance V R q}

variable [DecidableEq V] [NeZero q] {W : Wiring E d} {c : ℕ}

theorem decode (exp : Expands W c) (hc : 0 < c) (f : Port R → Fin q) :
    ∃ g, violated E g ≤ c * violated (split W).graph f := by
  obtain ⟨g, win⟩ := plurality_exists E f
  refine ⟨g, (round_bound E f g).trans ?_⟩
  rw [split_score, Nat.mul_add]
  exact Nat.add_le_add ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    (Nat.le_mul_of_pos_left _ hc)) (changed_le exp win)

theorem split_iff (exp : Expands W c) (hc : 0 < c) :
    Sat (split W).graph ↔ Sat E := by
  refine ⟨?_, split_sat W⟩
  rintro ⟨f, hf⟩
  obtain ⟨g, hg⟩ := decode exp hc f
  rw [(violated_zero_iff _ _).mpr hf, Nat.mul_zero] at hg
  exact ⟨g, (violated_zero_iff _ _).mp (Nat.eq_zero_of_le_zero hg)⟩

/-- The loss uses only the expansion constant and degree, not the
alphabet, number of vertices, or maximum original degree. -/
theorem split_far (exp : Expands W c) (hc : 0 < c) {a b : ℕ} (far : Far E a b) :
    Far (split W).graph a (b * (2 * (d+1) * c)) := by
  intro f
  obtain ⟨g, bound⟩ := decode exp hc f
  rw [(split_size (R := R) (d := d)).2]
  calc
    _ = a * Fintype.card R * (2 * (d+1)) := by ring
    _ ≤ b * (c * violated (split W).graph f) * (2 * (d+1)) :=
      Nat.mul_le_mul_right _ ((far g).trans (Nat.mul_le_mul_left _ bound))
    _ = _ := by ring

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud
