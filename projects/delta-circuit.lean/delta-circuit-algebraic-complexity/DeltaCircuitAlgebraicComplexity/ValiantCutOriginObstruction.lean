import DeltaCircuitAlgebraicComplexity.ValiantCutDiagonal

/-! In one cut every crossing wire of a fixed dimension has the same
price. At the origin the hub is free and every leg costs at most w.
These constraints already forbid demand 2w on even one target pair. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut
open Terminal

variable {d w : ℕ} {L R K : Type} [Field K] [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] (e : L ⊕ R ≃ Site d)
    {α u : ℝ} (hα : 0 ≤ α)

theorem origin_cap (C : Calibration (cost e K α hα) w 0 u)
    (a : Fin (2^w)) (k : Fin d) :
    (cost e K α hα).val (array K (along d a k)) ≤ w := by
  rw [along, wire_price]
  split
  · exact Nat.cast_nonneg _
  next ne =>
    by_contra! high
    have touch (p : Port d) :
        side e (.inl (endpoint p)) = side e (.inr p) := by
      by_contra diff
      have link := C.link a p
      rw [wire_price, ite_eq_right diff, length_origin, mul_one] at link
      exact high.not_ge link
    have mem (p : Port d) : members d (Loop.trunk d) (.inl (endpoint p)) := by
      simp [members, trunk_slots, (endpoint p).isLt]
    have cross := crosses_of_ne e (mem (k,false)) (mem (k,true)) (by rw [touch, touch]; exact ne)
    have free := C.diagonal w (Loop.trunk d) (by simp [trunk_slots])
    rw [width_origin, mul_zero, mul_zero] at free
    simp only [cost, share_across e K _ cross] at free
    exact high.not_ge (free.trans (Nat.cast_nonneg _))

theorem no_single_cut (hd : 0 < d) (hw : 0 < w)
    (C : Calibration (cost e K α hα) w 0 u)
    (edge : ∀ k, (cost e K α hα).val (array K (along d (0 : Fin (2^w)) k)) =
      2 * (w : ℝ)) : False := by
  have le := origin_cap e hα C 0 ⟨0,hd⟩
  rw [edge] at le
  linarith [Nat.cast_pos (α := ℝ) |>.mpr hw]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut
