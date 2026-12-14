import DeltaCircuitAlgebraicComplexity.ValiantBlockOperator

/-! Remove one letter per block from a monomial. Only positions in the
support of the remaining factor can require a correction. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.BlockRead
open MvPolynomial Finset SparseOperators
open scoped Classical

variable {I A K : Type} [DecidableEq I] [DecidableEq A] [Fintype I] [Fintype A] [Field K]

theorem fix_index (z : I → A) (i : I) :
    fixBlock i (monomial (index z) (1 : K)) = monomial (index z) 1 := by
  rw [index,monomial_sum_one]
  change fixBlock i (∏ j, (X (j,z j) : Poly I A K)) = ∏ j, X (j,z j)
  rw [fix_apply,sum_eq_single_of_mem (z i) (mem_univ _)]
  · rw [map_prod,← mul_prod_erase _ _ (mem_univ i)]
    simp only [bind₁_X_right]
    rw [show pin (K := K) i (z i) (i,z i) = 1 by simp [pin],one_mul]
    conv_rhs => rw [← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    apply prod_congr rfl
    intro j hj
    simp [pin,(mem_erase.mp hj).1]
  · intro a _ ne
    rw [map_prod,prod_eq_zero (mem_univ i) (by simp [pin,ne]),mul_zero]

omit [Fintype I] [Fintype A] in
theorem pin_away (r : I × A →₀ ℕ) (c : K) (i : I)
    (outside : i ∉ r.support.image Prod.fst) (a : A) :
    bind₁ (pin i a) (monomial r c) = monomial r c := by
  rw [bind₁_monomial,monomial_eq]
  congr 1
  apply prod_congr rfl
  intro x hx
  have ne : x.1 ≠ i := fun e => outside (mem_image.mpr ⟨x,hx,e⟩)
  simp [pin,ne]

theorem fix_away (z : I → A) (r : I × A →₀ ℕ) (c : K) (i : I)
    (outside : i ∉ r.support.image Prod.fst) :
    fixBlock i (monomial (index z + r) c) = monomial (index z + r) c := by
  have e : monomial (index z + r) c = monomial (index z) 1 * monomial r c := by
    rw [monomial_mul_monomial,one_mul]
  rw [e,fix_apply]
  simp only [map_mul,pin_away r c i outside,← mul_assoc,← sum_mul]
  rw [← fix_apply,fix_index]

theorem few_changes (z : I → A) (r : I × A →₀ ℕ) (c : K) (l : List I)
    (nd : l.Nodup) : bad fixBlock (monomial (index z + r) c) l ≤ r.degree := by
  unfold bad
  rw [← List.toFinset_card_of_nodup (nd.filter _)]
  have bound : r.support.card ≤ r.degree := by
    rw [Finsupp.degree_apply]
    simpa using sum_le_sum (s := r.support) (f := fun _ => 1) (g := fun j => r j)
      (fun j hj => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
  refine le_trans (card_le_card ?_) ((card_image_le (f := Prod.fst)).trans bound)
  intro i hi
  have ne := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
  simp only [decide_eq_true_eq] at ne
  exact not_not.mp fun out => ne (fix_away z r c i out)

theorem trimmed {p : Poly I A K} {k : ℕ} (cap : p.totalDegree ≤ Fintype.card I + k)
    (zeros : ∀ i, erase i p = 0) (l : List I) (nd : l.Nodup) :
    trim fixBlock l k p = full fixBlock l p := by
  conv_lhs => rw [as_sum p]
  conv_rhs => rw [as_sum p]
  apply exact_sum fixBlock commute
  intro d hd
  choose z hz using fun i => uses hd i (zeros i)
  have le : index z ≤ d := by
    rintro ⟨i,a⟩
    rw [exponent]
    split
    · rename_i e
      rw [← e]
      exact Nat.pos_of_ne_zero (hz i)
    · exact Nat.zero_le _
  obtain ⟨r,eq⟩ := exists_add_of_le le
  have deg := (le_totalDegree hd).trans cap
  change d.degree ≤ Fintype.card I + k at deg
  rw [eq,map_add,degree] at deg
  rw [eq]
  exact (few_changes z r _ l nd).trans (by omega)

end DeltaCircuit.AlgebraicComplexity.Valiant.BlockRead
