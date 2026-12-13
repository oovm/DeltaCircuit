import DeltaCircuitAlgebraicComplexity.ValiantGridScaleSurplus

/-! No per-edge accuracy is needed. If there is no separation, every
large enough scale count forces sparse savings on every fitting grid. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal Placement Placement.Directions
variable {K : Type} [Field K]

theorem separation_of_surplus (h : ∀ M : ℕ, ∃ n ≥ M, ∃ d : ℕ, 4^n ≤ d+1 ∧
    ∃ c : ℝ, 0 < c ∧ PowerFloor c (fullBlock d K) (blockRate d c (allowance d n))) :
    VF K ⊂ VBP K := by
  apply Scale.separation K
  intro k
  let C := 12*k+5
  obtain ⟨n,hn,d,fit,c,hc,floor⟩ := h (256*C+16)
  obtain ⟨F,a,low⟩ := (exact_power_dual (by unfold blockRate; positivity :
    0 < blockRate d c (allowance d n))).mp floor
  obtain ⟨B,hB⟩ := exists_nat_gt (c * Real.log 2)
  have add : Addition (F.cost c hc.le) B :=
    addition_of_global _ fun _ => F.addition hc.le hB.le
  refine ⟨d+1,(B+1)*(d+1),Nat.succ_pos _,by positivity,?_⟩
  intro u
  exact ⟨u,(0 : Fin (2^Scale.width u)),(0 : Fin (2^Scale.width u)),le_rfl,
    a.exclude_block (w := Scale.width u) hc low add fit hn (by unfold Scale.width; positivity)⟩

theorem sparse_surplus_of_no_separation (h : ¬ VF K ⊂ VBP K) :
    ∃ M : ℕ, ∀ n ≥ M, ∀ d : ℕ, 4^n ≤ d+1 → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      SparseDiscount d K (allowance d n) ε N := by
  by_contra! no
  apply h
  apply separation_of_surplus
  intro M
  obtain ⟨n,hn,d,fit,ε,hε,hard⟩ := no M
  let c := (2*(d:ℝ)+1)/ε
  have hc : 0 < c := by unfold c; positivity
  have rate : (2*d-allowance d n)/c ≤ ε := by
    rw [div_le_iff₀ hc,show ε*c = 2*d+1 by unfold c; field_simp]
    exact (sub_le_self _ (by unfold allowance; positivity)).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨n,hn,d,fit,c,hc,?_⟩
  intro N r e
  exact le_of_not_gt fun lt => hard N (discount_of_weight hc rate e lt)

theorem separation_of_surplus_obstruction (h : ∀ M : ℕ, ∃ n ≥ M, ∃ d : ℕ,
    4^n ≤ d+1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ j ≥ N,
      ¬ SparseDiscount d K (allowance d n / 2) ε j) : VF K ⊂ VBP K := by
  by_contra no
  obtain ⟨M,cheap⟩ := sparse_surplus_of_no_separation no
  obtain ⟨n,hn,d,fit,ε,hε,hard⟩ := h M
  obtain ⟨N,one⟩ := cheap n hn d fit ε hε
  obtain ⟨j,hj,bad⟩ := hard N
  exact bad (one.tile (by unfold allowance; positivity) hε hj)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
