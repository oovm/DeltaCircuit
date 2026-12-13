import DeltaCircuitAlgebraicComplexity.ValiantGridRadialBound

/-! Keep the exact radial loss and the exact coefficient of log k.
Only the remaining band of costly-switch families needs a separate proof. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k N : ℕ} {K : Type} [Field K] {c B : ℝ}

def RadialRange (d N k : ℕ) (c : ℝ) : Prop :=
  (c - radialSpan d / Real.log 2) * Real.log k <
    (2 - radialSpan d) * d * N

theorem radial_range_small (r : RadialRange d N k c) (hk : 0 < k) :
    (c - binaryScale) * Real.log k < (N:ℝ) / 3 := by
  have lo := mul_le_mul_of_nonneg_right
    (show 2 - radialSpan d ≤ reach d by linarith [(radial_bounds d).1])
    (Nat.cast_nonneg (α := ℝ) d)
  have hi := mul_le_mul_of_nonneg_right (lo.trans (reach_times_dim d).le)
    (Nat.cast_nonneg (α := ℝ) N)
  have rate : radialSpan d / Real.log 2 ≤ binaryScale :=
    div_le_div_of_nonneg_right (radial_bounds d).2 (Real.log_nonneg (by norm_num))
  have lp := Real.log_nonneg (show 1 ≤ (k:ℝ) by exact_mod_cast hk)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_sub_left rate c) lp)
    (lt_of_lt_of_le r (hi.trans_eq (by ring)))

theorem radial_many (hc : 0 < c) (hb : 0 < B)
    (a : UnderCap c (copies (fullBlock d K) N) B k)
    (out : ¬RadialRange d N k c) : (Real.exp (2/c)^d)^N ≤ k*B := by
  apply block_price_of_length hc hb (block_terms_pos hc a)
  have b := radial_length_bound hc a
  have le := le_of_not_gt out
  rw [mul_sub,← mul_div_assoc] at b
  rw [sub_mul c,div_mul_eq_mul_div] at le
  linarith only [b,le]

def RadialSwitchBound (d : ℕ) (K : Type) [Field K] (c : ℝ) : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧ ∀ (N : ℕ) (B : ℝ), 0 < B → ∀ k : ℕ, 2 ≤ k →
    RadialRange d N k c → ¬Covered d K c N B (k * k^d) →
    ∀ z : Fin k → Format (Arena d) K, FromFamily (copies (fullBlock d K) N) z →
      (∀ i, ∃ r, Stock d K c (z i) r ∧ r ≤ B) →
      SwitchConflict (copies (fullBlock d K) N) z k →
      (Real.exp (2/c)^d)^N ≤ D * (k*B)

theorem radial_switch_iff (hc : 0 < c) :
    RadialSwitchBound d K c ↔ SwitchBound d K c := by
  constructor
  · rintro ⟨D,hD,b⟩
    refine ⟨D,hD,?_⟩
    intro N B hb k hk _ miss z f s conflict
    by_cases r : RadialRange d N k c
    · exact b N B hb k hk r miss z f s conflict
    · exact (radial_many hc hb (f.under_cap s) r).trans
        (le_mul_of_one_le_left (by positivity) hD)
  · rintro ⟨D,hD,b⟩
    exact ⟨D,hD,fun N B hb k hk r => b N B hb k hk (radial_range_small r (by omega))⟩

theorem radial_iff_block (hc : 0 < c) (scale : d * binaryScale * (1 + d) ≤ c) :
    RadialSwitchBound d K c ↔ BlockBound d K c :=
  (radial_switch_iff hc).trans (switch_iff_block hc scale)

theorem separation_of_radial_bound (h : ∀ M : ℕ, ∃ d : ℕ, M ≤ d ∧
    ∃ c : ℝ, binaryScale < c ∧ d * binaryScale * (1 + d) ≤ c ∧ RadialSwitchBound d K c) :
    VF K ⊂ VBP K := by
  apply separation_of_switch_bound
  intro M
  obtain ⟨d,hd,c,hc,scale,b⟩ := h M
  exact ⟨d,hd,c,hc,scale,(radial_switch_iff (binaryScale_pos.trans hc)).mp b⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
