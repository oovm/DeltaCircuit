import DeltaCircuitBooleanComplexity.ModPrimeSigned

/-! Finite counting for random circuit approximations. All bounds are
cross-multiplied, so no probability or division conventions are needed. -/

namespace DeltaCircuit.BooleanComplexity.ModPrime

variable {I Ω X : Type} [Fintype I] [Fintype Ω] [Fintype X] {q s : Nat}

theorem card_event (E : Ω → Prop) [DecidablePred E] :
    Fintype.card {a // E a} = ∑ a, (if E a then 1 else 0 : Nat) := by
  rw [Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]

/-- A coordinate of the uniform product has its original distribution,
even when the seed types of different gates have different sizes. -/
theorem marginal_bound [DecidableEq I] (S : I → Type) [∀ i, Fintype (S i)]
    (i : I) (E : S i → Prop) [DecidablePred E]
    (localBound : Fintype.card {a // E a} * q ≤ Fintype.card (S i)) :
    Fintype.card {A : ∀ j, S j // E (A i)} * q ≤ Fintype.card (∀ j, S j) := by
  let R := (j : {j // j ≠ i}) → S j.val
  let e : (∀ j, S j) ≃ S i × R := Equiv.piSplitAt i S
  have count : Fintype.card {A : ∀ j, S j // E (A i)} =
      Fintype.card {a // E a} * Fintype.card R := by
    rw [card_event, card_event, Fintype.sum_equiv e (fun A => (if E (A i) then 1 else 0 : Nat))
      (fun z => if E z.1 then 1 else 0) (fun _ => rfl), Fintype.sum_prod_type,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    change (∑ _ : R, (if E a then 1 else 0 : Nat)) = _
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
  rw [count, Nat.mul_right_comm, Fintype.card_congr e, Fintype.card_prod]
  exact Nat.mul_le_mul_right _ localBound

/-- Charge each bad outcome to at least one local failure. The events need
not be independent and may overlap arbitrarily. -/
theorem union_bound (E : Ω → Prop) [DecidablePred E]
    (B : I → Ω → Prop) [∀ i, DecidablePred (B i)]
    (cover : ∀ a, E a → ∃ i, B i a)
    (bound : ∀ i, Fintype.card {a // B i a} * q ≤ Fintype.card Ω) :
    Fintype.card {a // E a} * q ≤ Fintype.card I * Fintype.card Ω := by
  have count : Fintype.card {a // E a} ≤ ∑ i, Fintype.card {a // B i a} := by
    simp only [card_event]
    rw [Finset.sum_comm (s := (Finset.univ : Finset I))]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases h : E a
    · obtain ⟨i, hi⟩ := cover a h
      rw [ite_eq_left h]
      exact (ite_eq_left hi : (if B i a then 1 else 0 : Nat) = 1).symm.le.trans
        (Finset.single_le_sum (f := fun j => if B j a then 1 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    · rw [ite_eq_right h]
      exact Nat.zero_le _
  refine (Nat.mul_le_mul_right q count).trans ?_
  rw [Finset.sum_mul]
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i))

/-- Exchange the two finite sums to fix a single seed for all inputs. -/
theorem fix_seed [Nonempty Ω] (E : X → Ω → Prop) [∀ x a, Decidable (E x a)]
    (bound : ∀ x, Fintype.card {a // E x a} * q ≤ s * Fintype.card Ω) :
    ∃ a, Fintype.card {x // E x a} * q ≤ s * Fintype.card X := by
  by_contra! bad
  have lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ => bad a)
  have le := Finset.sum_le_sum (s := Finset.univ) (fun x _ => bound x)
  simp only [card_event, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at lt le
  rw [Finset.sum_comm] at lt
  exact (lt.trans_le le).ne (by ac_rfl)

end DeltaCircuit.BooleanComplexity.ModPrime
