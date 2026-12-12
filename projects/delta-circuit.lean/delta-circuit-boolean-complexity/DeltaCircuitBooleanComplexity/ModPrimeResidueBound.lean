import DeltaCircuitBooleanComplexity.ModPrimeErrorRows

namespace DeltaCircuit.BooleanComplexity.ModPrime

open Finset MvPolynomial

variable {p q m r : Nat} [Fact p.Prime]

private theorem sampled_sum_zero (hq : 2 ≤ q) (a : Nat) (w : Slice m r → ZMod p)
    (P : Poly p (Fin (m+(q-1)))) (s : Finset (Fin m)) (room : P.totalDegree + r < s.card) :
    ∑ v ∈ s.powerset, (-1 : ZMod p) ^ v.card *
      (∑ t : Slice m r, w t * sampled hq a t.val v P) = 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_eq_zero fun t _ => ?_
  simp_rw [mul_left_comm ((-1 : ZMod p) ^ _) (w t)]
  rw [← Finset.mul_sum, sampled_zero hq a t.val s P (by rw [slice_card]; exact room), mul_zero]

/-- Mixed differences of the approximation defect recover one coefficient
at a time. The polynomial contribution cancels for every choice of weights. -/
theorem defect_read (hq : 2 ≤ q) (a : Nat) (w : Slice m r → ZMod p)
    (P : Poly p (Fin (m+(q-1)))) (s : Slice m r) (room : P.totalDegree + 2*r < m) :
    ∑ v ∈ s.valᶜ.powerset, (-1 : ZMod p) ^ v.card *
      (∑ t : Slice m r, w t * (residueBit p q (a + (v \ t.val).card) -
        sampled hq a t.val v P)) =
      w s * cyclicResponse p s.valᶜ (residueBit p q) a := by
  have big : P.totalDegree + r < s.valᶜ.card := by
    rw [card_compl, Fintype.card_fin, slice_card]
    omega
  simp only [mul_sub, sum_sub_distrib]
  rw [residue_diagonal, sampled_sum_zero hq a w P _ big, sub_zero]

theorem residue_record_injective (hq : 2 ≤ q) (diff : ¬ p ∣ q)
    (P : Poly p (Fin (m+(q-1)))) (room : P.totalDegree + 2*r < m) :
    ∃ a, Function.Injective (errorRows (r := r) hq a P) := by
  have pos : 0 < (powersetCard r (univ : Finset (Fin m))).card := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_pos (by omega)
  obtain ⟨u, hu⟩ := card_pos.mp pos
  let base : Slice m r := ⟨u, hu⟩
  obtain ⟨a, nz⟩ := residue_response_ne hq diff base.valᶜ
  refine ⟨a, ?_⟩
  intro w z same
  funext s
  have eq : s.valᶜ.card = base.valᶜ.card := by rw [card_compl, card_compl, slice_card, slice_card]
  have ne : cyclicResponse p s.valᶜ (residueBit p q) a ≠ 0 := by
    rw [cyclicResponse_card _ _ eq]
    exact nz
  apply mul_right_cancel₀ ne
  rw [← defect_read hq a w P s room, ← defect_read hq a z P s room]
  exact sum_congr rfl fun v _ => congrArg (_ * ·) (defect_eq hq a P same v)

/-- A single layer of independent responses suffices for the circuit bound.
The error set is counted on all m+q-1 inputs, not on individual restrictions. -/
theorem residue_errors (hq : 2 ≤ q) (diff : ¬ p ∣ q)
    (P : Poly p (Fin (m+(q-1)))) (room : P.totalDegree + 2*r < m) :
    m.choose r ≤ errors (modGate q) P := by
  obtain ⟨a, inj⟩ := residue_record_injective hq diff P room
  have h := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card] at h
  have hp : p.Prime := Fact.out
  have size : Fintype.card (Slice m r) = m.choose r := by
    unfold Slice
    rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
  rw [size] at h
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp h

end DeltaCircuit.BooleanComplexity.ModPrime
