import DeltaCircuitAlgebraicComplexity.ValiantAmplifyExposure

/-! Project an imperfect polynomial to an exact answer. Errors missing a group are unrestricted. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
open MvPolynomial Finset
open scoped Classical

variable {σ I A K : Type} [Field K] [Fintype I] [Fintype A]

def tag (I A : Type) [Fintype I] [Fintype A] (p : MvPolynomial σ K) :
    MvPolynomial (Input σ I A) K :=
  rename Sum.inl p * ∏ i : I, ∑ a : A, X (.inr (i,a))

variable [DecidableEq I] [DecidableEq A]

omit [DecidableEq A] in
theorem tag_drop (p : MvPolynomial σ K) (i : I) :
    dropGroup i (tag I A p) = 0 := by
  rw [dropGroup,tag,map_mul,map_prod,prod_eq_zero (mem_univ i),mul_zero]
  simp [WeightFilter.scale,weight]

omit [DecidableEq I] in
theorem tag_select (p : MvPolynomial σ K) (z : I → A) :
    bind₁ (select z) (tag I A p) = p := by
  rw [tag,map_mul,bind₁_rename,map_prod]
  simp [Function.comp_def,select,bind₁_X_left]

def filtered (q : MvPolynomial (Input σ I A) K) :=
  keep (univ : Finset I).toList q

omit [DecidableEq A] [Fintype A] in
theorem filtered_size (p : MvPolynomial (Input σ I A) K) :
    (filtered p).support.card ≤ p.support.card :=
  card_le_card fun _ hd => (keep_support _ _ hd).1

omit [DecidableEq A] [Fintype A] in
theorem filtered_all (p : MvPolynomial (Input σ I A) K) :
    ∀ d ∈ (filtered p).support, ∀ i, ∃ a, d (.inr (i,a)) ≠ 0 :=
  fun _ hd i => (keep_support _ _ hd).2 i (by simp)

theorem recover (p : MvPolynomial σ K) (q : MvPolynomial (Input σ I A) K)
    (few : (filtered (q - tag I A p)).support.card < Fintype.card A ^ Fintype.card I) :
    ∃ z : I → A, bind₁ (select z) (filtered q) = p := by
  obtain ⟨z,h⟩ := clean _ (filtered_all _) few
  unfold filtered at h
  rw [keep_sub,keep_fixed _ (tag I A p) (fun i _ => tag_drop _ _),
    map_sub,tag_select,sub_eq_zero] at h
  exact ⟨z,h⟩

theorem recover_plain (p : MvPolynomial σ K) (q : MvPolynomial (Input σ I A) K)
    (del : ∀ i, dropGroup i q = 0)
    (few : (q - tag I A p).support.card < Fintype.card A ^ Fintype.card I) :
    ∃ z : I → A, bind₁ (select z) q = p := by
  obtain ⟨z,h⟩ := recover p q ((filtered_size _).trans_lt few)
  unfold filtered at h
  rw [keep_fixed _ _ (fun i _ => del i)] at h
  exact ⟨z,h⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
