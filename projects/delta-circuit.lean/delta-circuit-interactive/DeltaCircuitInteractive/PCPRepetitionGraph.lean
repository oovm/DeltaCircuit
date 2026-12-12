import DeltaCircuitInteractive.PCPRepetitionGap
import DeltaCircuitInteractive.PCPScheduleScore

namespace DeltaCircuit.Interactive.PCP.Strategy

variable {X A R : Type} [DecidableEq A] [Fintype R] {q : ℕ} (P : Strategy X A R q)

/-- Maximization commutes with the power because the same optimal table
works in every coordinate, and every repeated witness is still one table. -/
theorem amplify_indepNum (t : ℕ) (x : X) :
    ((P.amplify t).graph x).indepNum = (P.graph x).indepNum ^ t := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := (P.amplify t).optimum x
    rw [← hw, amplify_accepted]
    exact Nat.pow_le_pow_left (P.accepted_le x w) t
  · obtain ⟨w, hw⟩ := P.optimum x
    rw [← hw, ← amplify_accepted]
    exact (P.amplify t).accepted_le x w

theorem amplify_nodes (t : ℕ) (x : X) :
    Fintype.card ((P.amplify t).Node x) ≤ (Fintype.card R * 2^q)^t := by
  refine ((P.amplify t).node_bound x).trans ?_
  rw [tuple_card, mul_pow, pow_mul]

theorem amplify_graph_gap {t : ℕ} (ht : t ≠ 0) (yes no : X → Prop) (c s : ℕ) :
    (P.verifier.Complete yes c ∧ P.verifier.Sound no s) ↔
      (∀ x, yes x → c^t ≤ ((P.amplify t).graph x).indepNum) ∧
      (∀ x, no x → ((P.amplify t).graph x).indepNum ≤ s^t) :=
  (P.amplify_gap ht yes no c s).symm.trans ((P.amplify t).graph_gap yes no _ _)

theorem amplify_polynomial_size (t : ℕ) (x : X) (b n d : ℕ)
    (tapes : Fintype.card R ≤ b * n^d) :
    Fintype.card ((P.amplify t).Node x) ≤ (b * 2^q)^t * n^(d*t) := by
  refine (P.amplify_nodes t x).trans ?_
  rw [pow_mul, ← mul_pow, mul_right_comm b]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ tapes) t

end DeltaCircuit.Interactive.PCP.Strategy
