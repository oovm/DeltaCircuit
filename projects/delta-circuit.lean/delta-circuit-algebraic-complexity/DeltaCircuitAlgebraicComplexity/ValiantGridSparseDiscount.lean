import DeltaCircuitAlgebraicComplexity.ValiantGridCommonScale

/-! The scale in the obstruction is a free parameter. At a sufficiently
large scale, the same decomposition has few branches and a fixed saving
on every branch, measured at scale one. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d N k : ℕ} {K : Type} [Field K] {c δ ε : ℝ}

def SparseDiscount (d : ℕ) (K : Type) [Field K] (δ ε : ℝ) (N : ℕ) : Prop :=
  ∃ k : ℕ, (k:ℝ) < Real.exp (ε*N) ∧
    UnderCap 1 (copies (fullBlock d K) N) (Real.exp ((2*d-δ)*N)) k

theorem blockRate_pow (d N : ℕ) (c δ : ℝ) :
    blockRate d c δ ^ N = Real.exp (((2*d-δ)*N)/c) := by
  rw [blockRate,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_nat_mul]
  congr 1
  ring

theorem SparseDiscount.positive (h : SparseDiscount d K δ ε N) : 0 < N := by
  obtain ⟨k,lt,u⟩ := h
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (block_terms_pos zero_lt_one u : 1 ≤ k)
  by_contra! bad
  rw [Nat.eq_zero_of_le_zero bad,Nat.cast_zero,mul_zero,Real.exp_zero] at lt
  exact lt.not_ge hk

theorem discount_of_weight {r : ℝ} (hc : 0 < c) (rate : (2*d-δ)/c ≤ ε)
    (exp : Expanded c (copies (fullBlock d K) N) r) (cheap : r < blockRate d c δ ^ N) :
    SparseDiscount d K δ ε N := by
  rw [blockRate_pow] at cheap
  obtain ⟨k,le,cap⟩ := exp.common_scale hc cheap.le
  refine ⟨k,(le.trans_lt cheap).trans_le (Real.exp_le_exp.mpr ?_),cap⟩
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg N)

theorem sparse_of_no_separation (h : ¬ VF K ⊂ VBP K) :
    ∃ M : ℕ, ∀ d ≥ M, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      SparseDiscount d K (tolerance d / 2) ε N := by
  obtain ⟨M,bad⟩ := compression_of_no_separation h
  refine ⟨M,fun d hd ε hε => ?_⟩
  let c := (2*(d:ℝ)+1)/ε
  have hc : 0 < c := by unfold c; positivity
  have rate : (2*d-tolerance d / 2)/c ≤ ε := by
    rw [div_le_iff₀ hc,show ε*c = 2*d+1 by unfold c; field_simp]
    linarith [tolerance_pos d]
  obtain ⟨N,r,exp,cheap⟩ := bad d hd c hc
  exact ⟨N,discount_of_weight hc rate exp cheap⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
