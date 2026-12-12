import DeltaCircuitBooleanComplexity.ModPrimeProbe

namespace DeltaCircuit.BooleanComplexity.ModPrime

open Finset MvPolynomial

variable {p q m : Nat} [Fact p.Prime]

/-- Outside t, changing a prefix bit does not change any suffix bit. -/
theorem probe_skip (hq : 2 ≤ q) (a : Nat) (t v : Finset (Fin m)) {i : Fin m}
    (miss : i ∉ t) (j : Fin (m + (q-1))) (ne : j ≠ Fin.castAdd (q-1) i) :
    probe hq a t (insert i v) j = probe hq a t v j := by
  have eq : insert i v ∩ t = v ∩ t := by
    ext k
    by_cases h : k = i
    · simp [h, miss]
    · simp [h]
  induction j using Fin.addCases with
  | left k =>
    have hk : k ≠ i := by rintro rfl; contradiction
    simp [probe_left, vertex, hk]
  | right k => simp [probe, eq]

noncomputable def sampled (hq : 2 ≤ q) (a : Nat) (t v : Finset (Fin m))
    (P : Poly p (Fin (m + (q-1)))) : ZMod p :=
  eval (fun j => bit p (probe hq a t v j)) P

private theorem sampled_monomial_zero (hq : 2 ≤ q) (a : Nat) (t s : Finset (Fin m))
    (u : Fin (m + (q-1)) →₀ Nat) (c : ZMod p)
    (room : u.support.card + t.card < s.card) :
    ∑ v ∈ s.powerset, (-1 : ZMod p) ^ v.card * sampled hq a t v (monomial u c) = 0 := by
  have big : u.support.card < ((s \ t).image (Fin.castAdd (q-1))).card := by
    rw [card_image_of_injective _ (Fin.castAdd_injective _ _)]
    have cap : (s ∩ t).card ≤ t.card := card_le_card inter_subset_right
    have := card_sdiff_add_card_inter s t
    omega
  obtain ⟨j, hj, miss⟩ := exists_mem_notMem_of_card_lt_card big
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  obtain ⟨inside, outside⟩ := mem_sdiff.mp hi
  apply cancel_free s i inside
  intro v
  unfold sampled
  rw [eval_monomial, eval_monomial]
  apply congrArg (c * ·)
  apply Finsupp.prod_congr
  intro k hk
  have ne : k ≠ Fin.castAdd (q-1) i := by rintro rfl; contradiction
  rw [probe_skip hq a t v outside k ne]

/-- A degree-D polynomial still has zero high response after the suffix
has been selected by the bits of t. The cost of that selection is |t|. -/
theorem sampled_zero (hq : 2 ≤ q) (a : Nat) (t s : Finset (Fin m))
    (P : Poly p (Fin (m + (q-1)))) (room : P.totalDegree + t.card < s.card) :
    ∑ v ∈ s.powerset, (-1 : ZMod p) ^ v.card * sampled hq a t v P = 0 := by
  have small (u : Fin (m + (q-1)) →₀ Nat) (hu : u ∈ P.support) :
      u.support.card + t.card < s.card := by
    refine lt_of_le_of_lt (Nat.add_le_add_right ?_ _) room
    refine le_trans ?_ (le_totalDegree hu)
    calc
      u.support.card = ∑ _ ∈ u.support, (1 : Nat) := by simp
      _ ≤ u.sum (fun _ e => e) :=
        sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  rw [P.as_sum]
  simp only [sampled, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_eq_zero fun u hu => sampled_monomial_zero hq a t s u _ (small u hu)

end DeltaCircuit.BooleanComplexity.ModPrime
