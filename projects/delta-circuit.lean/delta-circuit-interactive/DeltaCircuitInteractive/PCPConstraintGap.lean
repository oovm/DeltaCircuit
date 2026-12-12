import DeltaCircuitInteractive.PCPFixedAlphabet

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet

open Finset

variable {V R : Type} {q : ℕ} [Fintype R] (E : Instance V R q)

theorem weight_not_zero_iff (f : R → Bool) :
    weight (fun r => !f r) = 0 ↔ ∀ r, f r = true := by
  rw [weight, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [bit]

theorem violated_zero_iff (label : V → Fin q) :
    violated E label = 0 ↔ ∀ r, (E r).passes label = true :=
  weight_not_zero_iff _

theorem far_of_unsat (bad : ¬ Sat E) : Far E 1 (Fintype.card R) := by
  intro label
  have pos : 0 < violated E label := Nat.pos_of_ne_zero fun h =>
    bad ⟨label, (violated_zero_iff E label).mp h⟩
  rw [one_mul]
  exact Nat.le_mul_of_pos_right _ pos

theorem View.incidence_iff {k : ℕ} [NeZero k] (F : R → View V k) :
    Sat (incidence F) ↔ ∃ w, ∀ r, accepts F w r = true := by
  constructor
  · rintro ⟨label, ok⟩
    have h := rejected_le F label
    rw [(violated_zero_iff _ _).mpr ok] at h
    exact ⟨word label, (weight_not_zero_iff _).mp (Nat.eq_zero_of_le_zero h)⟩
  · rintro ⟨w, ok⟩
    exact satisfied F w ok

theorem shrink_iff [NeZero q] : Sat (shrink E) ↔ Sat E := by
  refine ⟨?_, shrink_sat E⟩
  rintro ⟨label, ok⟩
  cases isEmpty_or_nonempty R with
  | inl h => exact ⟨fun _ => 0, isEmptyElim⟩
  | inr h =>
    by_contra bad
    have bound := shrink_far E (far_of_unsat E bad) label
    rw [(violated_zero_iff _ _).mpr ok, Nat.mul_zero, one_mul, link_count] at bound
    exact (Nat.not_le_of_lt (Nat.mul_pos (Nat.mul_pos Fintype.card_pos
      (Nat.pow_pos (by decide))) (by decide))) bound

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet
