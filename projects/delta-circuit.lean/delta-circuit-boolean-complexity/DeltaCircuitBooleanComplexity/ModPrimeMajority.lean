import DeltaCircuitBooleanComplexity.ModPrimeDifference

namespace DeltaCircuit.BooleanComplexity.ModPrime

open MvPolynomial Finset

variable {p n r : Nat} [Fact p.Prime]

/-- Strict majority; ties are rejected. -/
def majority (n : Nat) (x : Fin n → Bool) : Bool :=
  decide (n / 2 < (univ.filter fun i => x i = true).card)

theorem majority_vertex (s : Finset (Fin n)) :
    majority n (vertex s) = decide (n / 2 < s.card) := by
  have eq : (univ.filter fun i => vertex s i = true) = s := by
    ext i
    simp [vertex]
  unfold majority
  rw [eq]

abbrev Slice (n r : Nat) := ↥(powersetCard r (univ : Finset (Fin n)))

theorem slice_card (s : Slice n r) : s.val.card = r :=
  (mem_powersetCard.mp s.property).2

/-- On the upper slice with r zeros these monomials form the coordinate basis. -/
noncomputable def mask (w : Slice n r → ZMod p) : Poly p (Fin n) :=
  ∑ s, C (w s) * ∏ i ∈ s.val, oneMinus (X i)

theorem mask_degree (w : Slice n r → ZMod p) : (mask w).totalDegree ≤ r := by
  refine totalDegree_finsetSum_le fun s _ => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, Nat.zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ s.val, (1 : Nat) := sum_le_sum fun i _ =>
      (degree_oneMinus (X i : Poly p (Fin n))).trans (totalDegree_X i).le
    _ = r := by simp [slice_card s]

theorem mask_read (w : Slice n r → ZMod p) (s : Slice n r) :
    atVertex s.valᶜ (mask w) = w s := by
  unfold atVertex mask
  rw [map_sum, sum_eq_single s]
  · rw [map_mul, eval_C, map_prod, prod_eq_one, mul_one]
    intro i hi
    simp [vertex, bit, hi]
  · intro u _ ne
    have witness : ¬ u.val ⊆ s.val := by
      intro sub
      exact ne (Subtype.ext (eq_of_subset_of_card_le sub (by rw [slice_card, slice_card])))
    obtain ⟨i, hi, miss⟩ := Finset.not_subset.mp witness
    rw [map_mul, map_prod, prod_eq_zero hi, mul_zero]
    simp [vertex, bit, miss]
  · exact fun h => (h (mem_univ _)).elim

/-- Recording a mask only at approximation errors preserves all its
coefficients. On the lower half, multiplying by P erases every non-error.
Mixed differences then propagate equality of the products to the upper slice. -/
theorem error_record_injective (P : Poly p (Fin n))
    (budget : P.totalDegree + r ≤ n / 2) (upper : n / 2 < n - r) :
    Function.Injective (fun w : Slice n r → ZMod p =>
      fun x : {x // error (majority n) P x} =>
        eval (fun i => bit p (x.val i)) (mask w)) := by
  intro u v same
  have agree (s : Finset (Fin n)) (bad : error (majority n) P (vertex s)) :
      atVertex s (mask u) = atVertex s (mask v) :=
    congrFun same ⟨vertex s, bad⟩
  have deg (w : Slice n r → ZMod p) : (P * mask w).totalDegree ≤ n / 2 :=
    (totalDegree_mul _ _).trans ((Nat.add_le_add_left (mask_degree w) _).trans budget)
  have eq (s : Finset (Fin n)) : atVertex s (P * mask u) = atVertex s (P * mask v) := by
    refine equal_on_cube (deg u) (deg v) ?_ s
    intro a ha
    unfold atVertex
    rw [map_mul, map_mul]
    by_cases bad : error (majority n) P (vertex a)
    · exact congrArg (_ * ·) (agree a bad)
    · have value := not_ne_iff.mp bad
      rw [value, majority_vertex, decide_eq_false (not_lt.mpr ha)]
      simp [bit]
  funext s
  have recover : atVertex s.valᶜ (mask u) = atVertex s.valᶜ (mask v) := by
    by_cases bad : error (majority n) P (vertex s.valᶜ)
    · exact agree _ bad
    · have high : n / 2 < s.valᶜ.card := by
        rw [card_compl, Fintype.card_fin, slice_card]
        exact upper
      have value := not_ne_iff.mp bad
      have h := eq s.valᶜ
      unfold atVertex at h
      rw [map_mul, map_mul, value, majority_vertex, decide_eq_true high] at h
      simpa [atVertex, bit] using h
  rwa [mask_read, mask_read] at recover

/-- A single upper slice already forces a binomial number of errors. -/
theorem majority_errors (P : Poly p (Fin n)) (budget : P.totalDegree + r ≤ n / 2)
    (upper : n / 2 < n - r) : n.choose r ≤ errors (majority n) P := by
  have h := Fintype.card_le_of_injective _ (error_record_injective P budget upper)
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card] at h
  have hp : p.Prime := Fact.out
  have size : Fintype.card (Slice n r) = n.choose r := by
    unfold Slice
    rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
  rw [size] at h
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp h

end DeltaCircuit.BooleanComplexity.ModPrime
