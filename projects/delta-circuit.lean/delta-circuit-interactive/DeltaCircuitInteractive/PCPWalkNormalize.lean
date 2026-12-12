import DeltaCircuitInteractive.PCPWalkBoundary

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk

open Finset Cloud

variable {P : Type} {d e q : ℕ}

variable [Fintype P]

theorem lazy_iff (G : Regular P d q) : Sat (lazyWalk G).graph ↔ Sat G.graph := by
  unfold Sat
  apply exists_congr
  intro f
  rw [← violated_zero_iff, ← violated_zero_iff, lazy_score]
  omega

theorem lazy_far (G : Regular P d q) {a b : ℕ} (far : Far G.graph a b) :
    Far (lazyWalk G).graph a (b*2) := by
  intro f
  have bound := far f
  rw [Fintype.card_prod, Fintype.card_fin] at bound
  rw [Fintype.card_prod, Fintype.card_fin, lazy_score]
  calc
    _ = a * (Fintype.card P * d) * 4 := by ring
    _ ≤ b * violated G.graph f * 4 := Nat.mul_le_mul_right 4 bound
    _ = _ := by ring

theorem prepared {V R : Type} [Fintype V] [Fintype R] [NeZero q] (E : Instance V R q) :
    ∃ G : Regular (Port R) 17 q, CutBound G.step 16 ∧
      CutBound (lazyWalk G).step 8 ∧ Reversible (lazyWalk G) (flip 17) ∧
      (Sat (lazyWalk G).graph ↔ Sat E) ∧
      (∀ f, ∃ g, violated E g ≤ 8 * violated (lazyWalk G).graph f) ∧
      ∀ a b, Far E a b → Far (lazyWalk G).graph a (b*1088) := by
  obtain ⟨G, h, sat, decode, gap⟩ := Expansion.normalize E
  refine ⟨G, h, lazy_expands G h, reversible G, (lazy_iff G).trans sat, ?_, ?_⟩
  · intro f
    rw [lazy_score, ← Nat.mul_assoc]
    exact decode f
  · intro a b far
    rw [show b*1088 = b*544*2 by ring]
    exact lazy_far G (gap a b far)

theorem prepared_size (R : Type) [Fintype R] :
    Fintype.card (Port R × PortSet 17) = Fintype.card R * 136 := by
  simp only [Port, PortSet, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk
