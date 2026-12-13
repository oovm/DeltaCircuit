import DeltaCircuitAlgebraicComplexity.ValiantGridPartialParity

/-! Any cheap full-block decomposition admits independent failing
projections. Every possible selection must contain an odd incidence witness. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Placement.Directions
variable {d N k : ℕ} {K : Type} [Field K] {c B : ℝ}
  {z : Fin k → Format (Arena d) K}

def Failing (y : Format (Arena d) K) (z : Fin k → Format (Arena d) K)
    (x : Fin k → Space d) (t : Fin k → ℝ) : Prop :=
  ∀ i, k * levelRank (height (x i)) (t i) (z i) < levelRank (height (x i)) (t i) y

def OddFamily (y : Format (Arena d) K) (z : Fin k → Format (Arena d) K) : Prop :=
  (∃ x t, Failing y z x t) ∧
  ∀ x t, Failing y z x t → OddIncidence (fun i => height (x i)) t

theorem odd_family_of_uncovered
    (f : FromFamily (copies (fullBlock d K) N) z)
    (s : ∀ i, ∃ r, Stock d K c (z i) r ∧ r ≤ B)
    (miss : ¬Covered d K c N B k) : OddFamily (copies (fullBlock d K) N) z := by
  constructor
  · have one (i : Fin k) : ∃ x t, k * levelRank (height x) t (z i) <
        levelRank (height x) t (copies (fullBlock d K) N) := by
      obtain ⟨r,stock,le⟩ := s i
      exact uncovered_iff.mp miss _ r stock le
    choose x t h using one
    exact ⟨x,t,h⟩
  · intro x t fail
    apply ((full_targets d K c).copies N).parity_shortfall f
    rw [Fintype.card_fin]
    exact fail

theorem cheap_odd_family (hc : 0 < c)
    (b : UnderCap c (copies (fullBlock d K) N) B k)
    (cheap : c * Real.log B + d * binaryScale * Real.log k < 2 * (d:ℝ) * N) :
    let y := copies (fullBlock d K) N
    ∃ z : Fin k → Format (Arena d) K, FromFamily y z ∧
      (∀ i, ∃ r, Stock d K c (z i) r ∧ r ≤ B) ∧ OddFamily y z := by
  obtain ⟨w,f,s⟩ := indexed_sources b
  exact ⟨w,f,s,odd_family_of_uncovered f s fun cov =>
    cheap.not_ge (cov.length hc (block_terms_pos hc b))⟩

theorem length_of_no_odd_family (hc : 0 < c) (hk : 0 < k)
    (f : FromFamily (copies (fullBlock d K) N) z)
    (s : ∀ i, ∃ r, Stock d K c (z i) r ∧ r ≤ B)
    (no : ¬OddFamily (copies (fullBlock d K) N) z) :
    2 * (d:ℝ) * N ≤ c * Real.log B + d * binaryScale * Real.log k := by
  have cov : Covered d K c N B k :=
    Classical.byContradiction fun miss => no (odd_family_of_uncovered f s miss)
  exact cov.length hc hk

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
