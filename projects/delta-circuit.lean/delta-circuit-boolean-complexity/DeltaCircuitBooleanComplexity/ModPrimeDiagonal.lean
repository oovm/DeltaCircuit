import DeltaCircuitBooleanComplexity.ModPrimePeriodic
import DeltaCircuitBooleanComplexity.ModPrimeMajority

namespace DeltaCircuit.BooleanComplexity.ModPrime

open Finset

variable {p q m r : Nat} [Fact p.Prime]

/-- A free coordinate ignored by a response pairs its terms with opposite signs. -/
theorem cancel_free (s : Finset (Fin m)) (i : Fin m) (hi : i ∈ s)
    (F : Finset (Fin m) → ZMod p) (skip : ∀ v, F (insert i v) = F v) :
    ∑ v ∈ s.powerset, (-1 : ZMod p) ^ v.card * F v = 0 := by
  conv_lhs => arg 1; arg 1; rw [← insert_erase hi]
  rw [sum_powerset_insert (notMem_erase i s), ← sum_add_distrib]
  refine sum_eq_zero fun v hv => ?_
  have miss : i ∉ v := fun h => notMem_erase i s (mem_powerset.mp hv h)
  rw [card_insert_of_notMem miss, pow_succ, skip, mul_neg_one, neg_mul, add_neg_cancel]

/-- The translating offset can be chosen once for the whole slice. -/
theorem cyclicResponse_card (s t : Finset (Fin m)) (same : s.card = t.card)
    (f : Nat → ZMod p) (a : Nat) :
    cyclicResponse p s f a = cyclicResponse p t f a := by
  induction s using Finset.induction_on generalizing t f with
  | empty =>
    have h : t = ∅ := card_eq_zero.mp same.symm
    rw [h]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at same
    obtain ⟨j, hj⟩ := card_pos.mp (show 0 < t.card by omega)
    have eq : s.card = (t.erase j).card := by rw [card_erase_of_mem hj]; omega
    rw [cyclicResponse_insert s i hi, ih _ eq]
    rw [← cyclicResponse_insert _ j (notMem_erase j t), insert_erase hj]

/-- On the face complementary to s, removing the variables of any other
r-set t loses a free coordinate. Only the diagonal coefficient survives. -/
theorem residue_diagonal (w : Slice m r → ZMod p) (s : Slice m r) (q a : Nat) :
    ∑ v ∈ s.valᶜ.powerset, (-1 : ZMod p) ^ v.card *
        (∑ t : Slice m r, w t * residueBit p q (a + (v \ t.val).card)) =
      w s * cyclicResponse p s.valᶜ (residueBit p q) a := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, sum_eq_single s]
  · unfold cyclicResponse
    rw [Finset.mul_sum]
    refine sum_congr rfl fun v hv => ?_
    have eq : v \ s.val = v := by
      ext i
      exact mem_sdiff.trans ⟨fun h => h.1, fun h => ⟨h, mem_compl.mp (mem_powerset.mp hv h)⟩⟩
    rw [eq, mul_left_comm]
  · intro t _ ne
    have miss : ¬ t.val ⊆ s.val := fun h =>
      ne (Subtype.ext (eq_of_subset_of_card_le h (by rw [slice_card, slice_card])))
    obtain ⟨i, hit, outside⟩ := Finset.not_subset.mp miss
    apply cancel_free s.valᶜ i (mem_compl.mpr outside)
    intro v
    have eq : insert i v \ t.val = v \ t.val := by
      ext j
      by_cases h : j = i
      · simp [h, hit]
      · simp [h]
    rw [eq]
  · exact fun h => (h (mem_univ _)).elim

end DeltaCircuit.BooleanComplexity.ModPrime
