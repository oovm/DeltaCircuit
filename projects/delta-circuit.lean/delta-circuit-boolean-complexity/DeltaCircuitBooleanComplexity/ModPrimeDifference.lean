import DeltaCircuitBooleanComplexity.ModPrimeApproximation

namespace DeltaCircuit.BooleanComplexity.ModPrime

open MvPolynomial Finset

variable {p n D : Nat} [Fact p.Prime]

def vertex (s : Finset (Fin n)) : Fin n → Bool := fun i => decide (i ∈ s)

noncomputable def atVertex (s : Finset (Fin n)) (P : Poly p (Fin n)) : ZMod p :=
  eval (fun i => bit p (vertex s i)) P

/-- Pair subsets differing in a variable absent from the monomial. -/
private theorem monomial_cancel (s : Finset (Fin n)) (u : Fin n →₀ Nat) (a : ZMod p)
    (small : u.support.card < s.card) :
    ∑ v ∈ s.powerset, (-1 : ZMod p) ^ v.card * atVertex v (monomial u a) = 0 := by
  obtain ⟨i, hi, miss⟩ := exists_mem_notMem_of_card_lt_card small
  have pair (v : Finset (Fin n)) :
      atVertex (insert i v) (monomial u a) = atVertex v (monomial u a) := by
    unfold atVertex
    rw [eval_monomial, eval_monomial]
    apply congrArg (a * ·)
    apply Finsupp.prod_congr
    intro j hj
    have ne : j ≠ i := by rintro rfl; contradiction
    simp [vertex, ne]
  conv_lhs => arg 1; arg 1; rw [← insert_erase hi]
  rw [sum_powerset_insert (notMem_erase i s), ← sum_add_distrib]
  refine sum_eq_zero fun v hv => ?_
  have hv' : i ∉ v := fun h => notMem_erase i s (mem_powerset.mp hv h)
  rw [card_insert_of_notMem hv', pow_succ, pair, mul_neg_one, neg_mul, add_neg_cancel]

/-- The alternating response on a face of order above the total degree
vanishes, including over fields of characteristic two. -/
theorem mixed_difference_zero (P : Poly p (Fin n)) (s : Finset (Fin n))
    (high : P.totalDegree < s.card) :
    ∑ v ∈ s.powerset, (-1 : ZMod p) ^ v.card * atVertex v P = 0 := by
  have small (u : Fin n →₀ Nat) (hu : u ∈ P.support) : u.support.card < s.card := by
    refine lt_of_le_of_lt (le_trans ?_ (le_totalDegree hu)) high
    calc
      u.support.card = ∑ _ ∈ u.support, (1 : Nat) := by simp
      _ ≤ u.sum (fun _ e => e) :=
        sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  rw [P.as_sum]
  simp only [atVertex, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_eq_zero fun u hu => monomial_cancel s u _ (small u hu)

/-- A degree-D polynomial function is determined by its restriction to
the weight ≤ D ball. No multilinearity of its formal representative is needed. -/
theorem equal_on_cube {P Q : Poly p (Fin n)}
    (hp : P.totalDegree ≤ D) (hq : Q.totalDegree ≤ D)
    (agree : ∀ s : Finset (Fin n), s.card ≤ D → atVertex s P = atVertex s Q)
    (s : Finset (Fin n)) : atVertex s P = atVertex s Q := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases low : s.card ≤ D
    · exact agree s low
    have vanish := mixed_difference_zero P s (lt_of_le_of_lt hp (lt_of_not_ge low))
    have vanish' := mixed_difference_zero Q s (lt_of_le_of_lt hq (lt_of_not_ge low))
    have hs : s ∈ s.powerset := mem_powerset.mpr (Subset.refl _)
    rw [← sum_erase_add _ _ hs] at vanish vanish'
    have eq : ∑ v ∈ s.powerset.erase s, (-1 : ZMod p) ^ v.card * atVertex v P =
        ∑ v ∈ s.powerset.erase s, (-1 : ZMod p) ^ v.card * atVertex v Q := by
      refine sum_congr rfl fun v hv => ?_
      obtain ⟨ne, mem⟩ := mem_erase.mp hv
      rw [ih v (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp mem, ne⟩)]
    rw [eq] at vanish
    exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (add_left_cancel (vanish.trans vanish'.symm))

end DeltaCircuit.BooleanComplexity.ModPrime
