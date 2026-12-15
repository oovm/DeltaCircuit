import DeltaCircuitAlgebraicComplexity.ValiantAmplifyQuartic

/-! An explicit exact branching family defeats sixth-power formulas even with arbitrarily many polynomially bounded coefficient errors. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
open MvPolynomial Finset
open scoped Classical

variable {K : Type} [Field K]

/-- At each sufficiently large length, even the best formula of the given
size makes more errors than any prescribed polynomial. -/
theorem many_errors (K : Type) [Field K] (a n : ℕ) (large : 16*(a+1) < n+1)
    (q : MvPolynomial ((encoded (wide K)).vars n) K) (small : Formula q (a*(n+1)^6)) :
    distance n ≤ errors (wide K) n q := by
  by_contra! few
  have low := formula_gap (by omega) small few
  have up := Nat.mul_lt_mul_of_pos_right large (show 0 < (n+1)^6 by positivity)
  rw [← pow_succ'] at up
  have one := Nat.one_le_pow 6 (n+1) (by omega)
  nlinarith

theorem far_sixth (K : Type) [Field K] (a b d : ℕ) :
    ∃ N, ∀ n ≥ N, ∀ q : MvPolynomial ((encoded (wide K)).vars n) K,
      Formula q (a*(n+1)^6) → b*(n+1)^d < (q - (encoded (wide K)).poly n).support.card := by
  obtain ⟨t,h⟩ := unbounded_exponent b d
  refine ⟨max t (16*(a+1)),fun n hn q small => ?_⟩
  exact (h n (by omega)).trans_le ((many_errors K a n (by omega) q small).trans
    (filtered_size _))

/-- The approximation model can make arbitrary errors, at any degrees,
as long as the number of wrong formal coefficients is polynomial. -/
def approximate (K : Type) [Field K] : Set (Family K) :=
  {p | Admissible p ∧ ∃ a b d : ℕ, ∀ n, ∃ q : MvPolynomial (p.vars n) K,
    Formula q (a*(n+1)^6) ∧ (q - p.poly n).support.card ≤ b*(n+1)^d}

theorem excluded (K : Type) [Field K] : encoded (wide K) ∉ approximate K := by
  rintro ⟨_,a,b,d,h⟩
  obtain ⟨n,fail⟩ := far_sixth K a b d
  obtain ⟨q,small,close⟩ := h n
  exact (fail n le_rfl q small).not_ge close

theorem branch_witness (K : Type) [Field K] :
    encoded (wide K) ∈ AtScale (Computes .branch) (fun n => (n+1)^6) ∧
      encoded (wide K) ∉ approximate K :=
  ⟨⟨admissible (wide_admissible K),20,small_branch K⟩,excluded K⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
