import DeltaCircuitAlgebraicComplexity.ValiantGridConstantBranches
import DeltaCircuitAlgebraicComplexity.ValiantGridSurplusSeparation

/-! A failure of formula separation yields one fixed branch count for all
large powers on each fitting grid, at any slightly smaller discount. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {K : Type} [Field K]

theorem constant_of_no_separation (h : ¬ VF K ⊂ VBP K) :
    ∃ M : ℕ, ∀ s ≥ M, ∀ d : ℕ, 0 < d → 4^s ≤ d+1 →
      ∀ γ : ℝ, γ < allowance d s / 2 → ∃ C N : ℕ, ∀ j ≥ N,
        UnderCap 1 (copies (fullBlock d K) j) (Real.exp ((2*d-γ)*j)) C := by
  obtain ⟨M,cheap⟩ := sparse_surplus_of_no_separation h
  refine ⟨M,?_⟩
  intro s hs d hd fit γ lt
  obtain ⟨C,N,ε,hε,compress⟩ := constant_branches K hd (2*d-allowance d s/2)
    (sub_pos.mpr lt)
  obtain ⟨n,one⟩ := cheap s hs d fit ε hε
  refine ⟨C,max N n,?_⟩
  intro j hj
  obtain ⟨big,tile⟩ := max_le_iff.mp hj
  obtain ⟨k,few,cap⟩ := one.tile (by unfold allowance; positivity) hε tile
  have bound := compress j big k (block_terms_pos zero_lt_one cap) few _ cap
  rwa [show 2*(d:ℝ)-allowance d s/2 + (allowance d s/2 - γ) = 2*d-γ by ring] at bound

theorem separation_of_constant_obstruction (h : ∀ M : ℕ, ∃ s ≥ M, ∃ d : ℕ, 0 < d ∧
    4^s ≤ d+1 ∧ ∃ γ : ℝ, γ < allowance d s / 2 ∧ ∀ C N : ℕ, ∃ j ≥ N,
      ¬ UnderCap 1 (copies (fullBlock d K) j) (Real.exp ((2*d-γ)*j)) C) :
    VF K ⊂ VBP K := by
  by_contra no
  obtain ⟨M,cheap⟩ := constant_of_no_separation no
  obtain ⟨s,hs,d,hd,fit,γ,lt,hard⟩ := h M
  obtain ⟨C,N,all⟩ := cheap s hs d hd fit γ lt
  obtain ⟨j,hj,bad⟩ := hard C N
  exact bad (all j hj)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
