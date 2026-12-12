import DeltaCircuitAlgebraicComplexity.ValiantCutSum

/-! The two opposite extensions agree on every terminal. Each leg
crosses once, a separated pair twice, and no internal broadcast crosses. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut
open Mixed Terminal

variable {d w : ℕ} {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (e : L ⊕ R ≃ Port d)

def perBit : ℝ := (Real.log 2)⁻¹

theorem perBit_nonneg : 0 ≤ perBit :=
  inv_nonneg.mpr (Real.log_nonneg (by norm_num))

theorem perBit_log (w : ℕ) : perBit * Real.log (Fintype.card (Fin (2^w))) = w := by
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_left_comm]
  rw [perBit, inv_mul_cancel₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne', mul_one]

def balanced (K : Type) [Field K] := both e K perBit perBit_nonneg

theorem internal_free (K : Type) [Field K] (j : ℕ) (t : Profile ℕ) :
    (balanced e K).val (array K (share (0 : Fin (2^j)) (members d t))) = 0 := by
  have l : ¬crosses (extend (allLeft d) e) (members d t) := by
    apply no_cross
    rintro (i | p) (k | q) hi hk
    · rw [left_slot, left_slot]
    · exact False.elim hk
    · exact False.elim hi
    · exact False.elim hi
  have r : ¬crosses (extend (allRight d) e) (members d t) := by
    apply no_cross
    rintro (i | p) (k | q) hi hk
    · rw [right_slot, right_slot]
    · exact False.elim hk
    · exact False.elim hi
    · exact False.elim hi
  simp only [balanced, both, Cost.plus, local_free _ _ _ _ _ l,
    local_free _ _ _ _ _ r, add_zero]

theorem leg_exact (K : Type) [Field K] (a : Fin (2^w)) (i : Fin (d+1)) (p : Port d) :
    (balanced e K).val (array K (wire a (.inl i) (.inr p))) = w := by
  simp only [balanced, both, Cost.plus, wire_price, left_slot, right_slot,
    extend_port, perBit_log]
  cases side e p <;> simp

theorem pair_exact (K : Type) [Field K] (a : Fin (2^w)) (p q : Port d)
    (h : side e p ≠ side e q) :
    (balanced e K).val (array K (wire a (.inr p) (.inr q))) = 2 * (w : ℝ) := by
  simp only [balanced, both, Cost.plus, wire_price, extend_port, h, ↓reduceIte, perBit_log]
  ring

theorem balanced_origin (K : Type) [Field K] (w : ℕ) (u : ℝ) :
    Calibration (balanced e K) w 0 u where
  diagonal j t _ := by rw [internal_free, width_origin, mul_zero, mul_zero]
  link a p := by rw [leg_exact, length_origin, mul_one]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut
