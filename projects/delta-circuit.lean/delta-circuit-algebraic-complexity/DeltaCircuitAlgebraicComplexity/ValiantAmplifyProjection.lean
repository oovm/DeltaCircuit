import DeltaCircuitAlgebraicComplexity.ValiantAmplifyStrict

/-! Simple projections contract coefficient distance, including errors of arbitrary degree. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
open MvPolynomial Finset
open scoped Classical

variable {σ τ K : Type} [Field K] {f : σ → MvPolynomial τ K}

theorem one_term (h : Simple f) (d : σ →₀ ℕ) (c : K) :
    ∃ e b, bind₁ f (monomial d c) = monomial e b := by
  induction d using Finsupp.induction₂ with
  | zero => exact ⟨0,c,by simp [← C_apply]⟩
  | add_single i n d _ _ ih =>
    obtain ⟨e,b,hb⟩ := ih
    rw [monomial_add_single,map_mul,hb,map_pow,bind₁_X_right]
    rcases h i with ⟨a,ha⟩|⟨j,hj⟩
    · rw [ha,← map_pow,C_apply,monomial_mul_monomial]
      exact ⟨_,_,rfl⟩
    · rw [hj,← monomial_add_single]
      exact ⟨_,_,rfl⟩

theorem contract (h : Simple f) (p : MvPolynomial σ K) :
    (bind₁ f p).support.card ≤ p.support.card := by
  conv_lhs => rw [as_sum p,map_sum]
  apply (card_le_card support_sum).trans
  apply le_trans (card_biUnion_le_card_mul _ _ 1 ?_) (by simp)
  intro d _
  obtain ⟨e,b,eq⟩ := one_term h d (p.coeff d)
  rw [eq]
  exact (card_le_card support_monomial_subset).trans (by simp)

theorem Stable.pull {M : Measure K} (h : Stable M) (simple : Simple f)
    {p q : MvPolynomial σ K} {s : ℕ} (small : M q s) :
    M (bind₁ f q) s ∧
      (bind₁ f q - bind₁ f p).support.card ≤ (q-p).support.card :=
  ⟨h.project small simple,by rw [← map_sub]; exact contract simple _⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
