import DeltaCircuitAlgebraicComplexity.ValiantLoopRewire

/-! A common score must distinguish the incidence pattern, not just
the left-versus-right rank. The cyclic matching has the same rank but
fits inside the single-tree saving bound. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Terminal.Loop
open Placement

variable {K : Type} [Field K] {d w B n : ℕ}

theorem loop_saving (fits : 4^n ≤ d+2) (enough : 264 ≤ n) (wide : d+1 ≤ w) :
    supply (d+1) w (stepSize (d+1)) (site (loopTree w d) n) (loopTree w d) +
      (w:ℝ)/((d:ℝ)+2) ≤ 2*((d:ℝ)+1)*w := by
  have ord : (loopTree w d).slots.Perm (List.range (d+2)) := (shape w d).1 ▸ .refl _
  have depth : (loopTree w d).longest ≤ 2*w := by rw [(shape w d).2]; omega
  have le := saving (d := d+1) (C := 2) ord fits enough depth
  push_cast at le
  rwa [show (d:ℝ)+1+1 = d+2 by ring] at le

theorem price_drop (c : Certificate K (d+1) w B)
    (fits : 4^n ≤ d+2) (enough : 264 ≤ n) (wide : d+1 ≤ w)
    (a b : Fin (2^w)) :
    c.score.price c.scale (expose (d+1) a b (group K w d)) + (w:ℝ)/((d:ℝ)+2) ≤
    c.score.price c.scale (equality (d+1) (Fin (2^w)) K) := by
  have ord : (loopTree w d).slots.Perm (List.range (d+2)) := (shape w d).1 ▸ .refl _
  have cost := c.local_le a b (group K w d) n ord (nonzero K a b d)
  have lower := c.target_le
  rw [Nat.cast_add, Nat.cast_one] at lower
  exact (add_le_add_left cost _).trans ((loop_saving fits enough wide).trans lower)

theorem rotation_strict (c : Certificate K (d+1) w B)
    (fits : 4^n ≤ d+2) (enough : 264 ≤ n) (wide : d+1 ≤ w) :
    c.score.price c.scale (rewire (finRotate (d+1)) (equality (d+1) (Fin (2^w)) K)) <
    c.score.price c.scale (equality (d+1) (Fin (2^w)) K) := by
  let a : Fin (2^w) := ⟨0, by positivity⟩
  have drop := price_drop c fits enough wide a a
  rw [rotated] at drop
  have hw : 0 < w := Nat.lt_of_lt_of_le (Nat.succ_pos _) wide
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) drop

theorem not_rank_only (c : Certificate K (d+1) w B)
    (fits : 4^n ≤ d+2) (enough : 264 ≤ n) (wide : d+1 ≤ w) :
    ¬ ∃ F : ℕ → ℝ, ∀ f : Table (d+1) (Fin (2^w)) K, f ≠ 0 →
      c.score.price c.scale f = F (flat f).rank := by
  rintro ⟨F, h⟩
  let a : Fin (2^w) := ⟨0, by positivity⟩
  have ne := nonzero K a a d
  rw [rotated] at ne
  have bad := rotation_strict c fits enough wide
  rw [h _ ne, h _ (equality_ne_zero _ K a), flat_rank] at bad
  exact lt_irrefl _ bad

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Terminal.Loop
