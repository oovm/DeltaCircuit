import DeltaCircuitAlgebraicComplexity.ValiantGridCoveredSum

/-! A remaining counterexample must use at least two terms and
defeat every affordable common profile, possibly on different cuts. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Placement.Directions
variable {d N k : ℕ} {K : Type} [Field K] {c B : ℝ}

theorem block_one_iff (hc : 0 < c) :
    UnderCap c (copies (fullBlock d K) N) B 1 ↔ (Real.exp (2/c)^d)^N ≤ B :=
  ((full_targets d K c).copies N).one_iff hc

theorem uncovered_iff :
    ¬Covered d K c N B k ↔
      ∀ z p, Stock d K c z p → p ≤ B → ∃ (x : Space d) (t : ℝ),
        k * levelRank (height x) t z < levelRank (height x) t (copies (fullBlock d K) N) := by
  unfold Covered Covers
  push Not
  rfl

def UncoveredBound (d : ℕ) (K : Type) [Field K] (c : ℝ) : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧ ∀ (N : ℕ) (B : ℝ), 0 < B → ∀ k : ℕ, 2 ≤ k →
    (c-binaryScale) * Real.log k < (N:ℝ)/3 →
    ¬Covered d K c N B k →
    UnderCap c (copies (fullBlock d K) N) B k → (Real.exp (2/c)^d)^N ≤ D * (k*B)

theorem uncovered_iff_block (hc : 0 < c) (scale : d * binaryScale ≤ c) :
    UncoveredBound d K c ↔ BlockBound d K c := by
  rw [← few_iff_block hc]
  constructor
  · rintro ⟨D,hD,u⟩
    refine ⟨D,hD,?_⟩
    intro N B hb k small h
    have hk := block_terms_pos hc h
    have le : (k:ℝ)*B ≤ D*(k*B) := le_mul_of_one_le_left (by positivity) hD
    by_cases one : k = 1
    · subst k
      apply le_trans _ le
      rw [Nat.cast_one,one_mul]
      exact (block_one_iff hc).mp h
    by_cases cov : Covered d K c N B k
    · exact (cov.price hc hk hb scale).trans le
    exact u N B hb k (by omega) small cov h
  · rintro ⟨D,hD,u⟩
    exact ⟨D,hD,fun N B hb k _ small _ h => u N B hb k small h⟩

theorem separation_of_uncovered (h : ∀ M : ℕ, ∃ d : ℕ, M ≤ d ∧
    ∃ c : ℝ, binaryScale < c ∧ d * binaryScale ≤ c ∧ UncoveredBound d K c) :
    VF K ⊂ VBP K := by
  apply separation_of_block_bound
  intro M
  obtain ⟨d,hd,c,hc,scale,b⟩ := h M
  have pos := binaryScale_pos.trans hc
  exact ⟨d,hd,c,pos,(uncovered_iff_block pos scale).mp b⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
