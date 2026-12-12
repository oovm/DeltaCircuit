import DeltaCircuitAlgebraicComplexity.ValiantGridLengthBound

/-! With a fixed scale above the binary threshold, all sufficiently
large lists of summands already pay the full terminal price. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d N k : ℕ} {K : Type} [Field K] {c B : ℝ}

def binaryScale : ℝ := 2 / Real.log 2

theorem binaryScale_pos : 0 < binaryScale :=
  div_pos (by norm_num) (Real.log_pos (by norm_num))

theorem block_price_of_length (hc : 0 < c) (hb : 0 < B) (hk : 0 < k)
    (h : 2 * (d:ℝ) * N ≤ c * Real.log B + c * Real.log k) :
    (Real.exp (2/c)^d)^N ≤ k*B := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
    Real.log_pow, Real.log_exp, Real.log_mul kp.ne' hb.ne']
  apply le_of_mul_le_mul_left _ hc
  convert h using 1
  · field_simp
  · ring

theorem many_terms (hc : 0 < c) (hb : 0 < B)
    (h : UnderCap c (copies (fullBlock d K) N) B k)
    (many : (N:ℝ)/3 ≤ (c-binaryScale) * Real.log k) :
    (Real.exp (2/c)^d)^N ≤ k*B := by
  apply block_price_of_length hc hb (block_terms_pos hc h)
  unfold binaryScale at many
  linarith [block_gap hc h]

theorem small_grid_bound (K : Type) [Field K] (hd : d < 3) :
    BlockBound d K binaryScale := by
  refine ⟨1,zero_lt_one,?_⟩
  intro N B hb k h
  rw [one_mul]
  have z : reach d = 0 := by simp [reach, Nat.div_eq_of_lt hd]
  have w := block_length_bound binaryScale_pos h
  rw [z, sub_zero] at w
  exact block_price_of_length binaryScale_pos hb (block_terms_pos binaryScale_pos h) w

def FewTerms (d : ℕ) (K : Type) [Field K] (c : ℝ) : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧ ∀ (N : ℕ) (B : ℝ), 0 < B → ∀ k : ℕ,
    (c-binaryScale) * Real.log k < (N:ℝ)/3 →
    UnderCap c (copies (fullBlock d K) N) B k → (Real.exp (2/c)^d)^N ≤ D * (k*B)

theorem few_iff_block (hc : 0 < c) : FewTerms d K c ↔ BlockBound d K c := by
  constructor
  · rintro ⟨D,hD,h⟩
    refine ⟨D,zero_lt_one.trans_le hD,?_⟩
    intro N B hb k a
    rcases lt_or_ge ((c-binaryScale) * Real.log k) ((N:ℝ)/3) with l | g
    · exact h N B hb k l a
    · exact (many_terms hc hb a g).trans (le_mul_of_one_le_left (by positivity) hD)
  · rintro ⟨D,_,h⟩
    refine ⟨max D 1,le_max_right _ _,?_⟩
    intro N B hb k _ a
    exact (h N B hb k a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem separation_of_few_terms (h : ∀ M : ℕ, ∃ d : ℕ, M ≤ d ∧
    ∃ c : ℝ, binaryScale < c ∧ FewTerms d K c) : VF K ⊂ VBP K := by
  apply separation_of_block_bound
  intro M
  obtain ⟨d,hd,c,hc,b⟩ := h M
  have pos := binaryScale_pos.trans hc
  exact ⟨d,hd,c,pos,(few_iff_block pos).mp b⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
