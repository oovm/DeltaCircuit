import DeltaCircuitAlgebraicComplexity.ValiantGridSwitchPrice

/-! At a fixed scale it suffices to bound decompositions that defeat a
larger common rank budget and retain a conflict on switches of factor above k. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k : ℕ} {K : Type} [Field K] {c B : ℝ} {y : Format (Arena d) K}
    {z : Fin k → Format (Arena d) K}

theorem FromFamily.under_cap (f : FromFamily y z)
    (s : ∀ i, ∃ r, Stock d K c (z i) r ∧ r ≤ B) : UnderCap c y B k := by
  let := y.finite
  obtain ⟨g,total,loc⟩ := f
  have part (u : Finset (Fin k)) : Capped d K c y.alphabet B (∑ i ∈ u, g i) u.card := by
    induction u using Finset.induction_on with
    | empty => simp only [Finset.sum_empty,Finset.card_empty]; exact .zero
    | @insert i u hi ih =>
      obtain ⟨q,a,b⟩ := s i
      rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,add_comm u.card]
      exact .plus (.term ⟨z i,a,loc i⟩ b) ih
  have h := part Finset.univ
  rw [total,Finset.card_univ,Fintype.card_fin] at h
  exact h

def SwitchBound (d : ℕ) (K : Type) [Field K] (c : ℝ) : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧ ∀ (N : ℕ) (B : ℝ), 0 < B → ∀ k : ℕ, 2 ≤ k →
    (c-binaryScale) * Real.log k < (N:ℝ)/3 →
    ¬Covered d K c N B (k * k^d) →
    ∀ z : Fin k → Format (Arena d) K, FromFamily (copies (fullBlock d K) N) z →
      (∀ i, ∃ r, Stock d K c (z i) r ∧ r ≤ B) →
      SwitchConflict (copies (fullBlock d K) N) z k →
      (Real.exp (2/c)^d)^N ≤ D * (k*B)

theorem switch_iff_block (hc : 0 < c) (scale : d * binaryScale * (1 + d) ≤ c) :
    SwitchBound d K c ↔ BlockBound d K c := by
  rw [← few_iff_block hc]
  constructor
  · rintro ⟨D,hD,a⟩
    refine ⟨D,hD,?_⟩
    intro N B hb k small cap
    have hk := block_terms_pos hc cap
    have le : (k:ℝ)*B ≤ D*(k*B) := le_mul_of_one_le_left (by positivity) hD
    by_cases one : k = 1
    · subst k
      apply le_trans _ le
      rw [Nat.cast_one,one_mul]
      exact (block_one_iff hc).mp cap
    by_cases cov : Covered d K c N B (k * k^d)
    · have l := cov.length hc (by positivity)
      rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at l
      apply le_trans _ le
      apply block_price_of_length hc hb hk
      have lp := Real.log_nonneg (show 1 ≤ (k:ℝ) by exact_mod_cast hk)
      linarith only [l,mul_le_mul_of_nonneg_right scale lp]
    obtain ⟨w,f,s⟩ := indexed_sources cap
    exact a N B hb k (by omega) small cov w f s (switch_conflict_of_uncovered hk f s cov)
  · rintro ⟨D,hD,a⟩
    exact ⟨D,hD,fun N B hb k _ small _ _ f s _ => a N B hb k small (f.under_cap s)⟩

theorem separation_of_switch_bound (h : ∀ M : ℕ, ∃ d : ℕ, M ≤ d ∧
    ∃ c : ℝ, binaryScale < c ∧ d * binaryScale * (1 + d) ≤ c ∧ SwitchBound d K c) :
    VF K ⊂ VBP K := by
  apply separation_of_block_bound
  intro M
  obtain ⟨d,hd,c,hc,scale,b⟩ := h M
  have pos := binaryScale_pos.trans hc
  exact ⟨d,hd,c,pos,(switch_iff_block pos scale).mp b⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
