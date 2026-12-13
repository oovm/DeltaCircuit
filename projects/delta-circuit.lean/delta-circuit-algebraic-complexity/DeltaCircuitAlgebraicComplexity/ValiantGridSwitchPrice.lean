import DeltaCircuitAlgebraicComplexity.ValiantGridSwitchParity

/-! A cheap decomposition forces conflicts even after discarding every
switch below a prescribed threshold. No uniform choice of a bad cut is assumed. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Placement.Directions
variable {d N k m : ℕ} {K : Type} [Field K] {c B : ℝ}
  {z : Fin k → Format (Arena d) K}

def DeepFailure (y : Format (Arena d) K) (z : Fin k → Format (Arena d) K)
    (m : ℕ) (x : Fin k → Space d) (t : Fin k → ℝ) : Prop :=
  ∀ i, k * m^d * levelRank (height (x i)) (t i) (z i) < levelRank (height (x i)) (t i) y

def SwitchConflict (y : Format (Arena d) K) (z : Fin k → Format (Arena d) K) (m : ℕ) : Prop :=
  (∃ x t, DeepFailure y z m x t) ∧ ∀ x t, DeepFailure y z m x t →
    OddIncidence (fun i => screen (z i) (height (x i)) (t i) m) t

theorem switch_conflict_of_uncovered (hm : 1 ≤ m)
    (f : FromFamily (copies (fullBlock d K) N) z)
    (s : ∀ i, ∃ r, Stock d K c (z i) r ∧ r ≤ B)
    (miss : ¬Covered d K c N B (k * m^d)) :
    SwitchConflict (copies (fullBlock d K) N) z m := by
  constructor
  · have one (i : Fin k) : ∃ x t, k * m^d * levelRank (height x) t (z i) <
        levelRank (height x) t (copies (fullBlock d K) N) := by
      obtain ⟨r,stock,le⟩ := s i
      exact uncovered_iff.mp miss _ r stock le
    choose x t h using one
    exact ⟨x,t,h⟩
  · intro x t low
    apply ((full_targets d K c).copies N).screen_shortfall f _ hm
    · exact low
    · exact fun i => (s i).imp fun _ a => a.1

theorem switch_price (hc : 0 < c) (hk : 0 < k) (hm : 1 ≤ m)
    (f : FromFamily (copies (fullBlock d K) N) z)
    (s : ∀ i, ∃ r, Stock d K c (z i) r ∧ r ≤ B)
    (no : ¬SwitchConflict (copies (fullBlock d K) N) z m) :
    2 * (d:ℝ) * N ≤ c * Real.log B + d * binaryScale * (Real.log k + d * Real.log m) := by
  have cov : Covered d K c N B (k * m^d) :=
    Classical.byContradiction fun miss => no (switch_conflict_of_uncovered hm f s miss)
  have pos : 0 < m := hm
  have le := cov.length hc (by positivity)
  rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at le
  exact le

theorem cheap_switch_conflict (hc : 0 < c) (hm : 1 ≤ m)
    (b : UnderCap c (copies (fullBlock d K) N) B k)
    (cheap : c * Real.log B + d * binaryScale * (Real.log k + d * Real.log m) <
      2 * (d:ℝ) * N) :
    let y := copies (fullBlock d K) N
    ∃ z : Fin k → Format (Arena d) K, FromFamily y z ∧
      (∀ i, ∃ r, Stock d K c (z i) r ∧ r ≤ B) ∧ SwitchConflict y z m := by
  obtain ⟨w,f,s⟩ := indexed_sources b
  exact ⟨w,f,s,Classical.byContradiction fun no =>
    cheap.not_ge (switch_price hc (block_terms_pos hc b) hm f s no)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
