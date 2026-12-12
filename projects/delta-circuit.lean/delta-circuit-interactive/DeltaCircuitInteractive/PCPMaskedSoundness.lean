import DeltaCircuitInteractive.PCPMaskedVerifier

namespace DeltaCircuit.Interactive.PCP.Hadamard

open BLR Finset

variable {I : Type} [Fintype I] {d : ℕ} (T : I → Trial d) (f : Cube d → Bool)

/-- Sum the five possible corruptions over all trials without assuming
that the masked addresses are distinct or independent. -/
theorem trial_sum {g : Cube d → Bool} (lin : Linear g) :
    Fintype.card (Cube d) * weight (fun i => (T i).fault g) ≤
      (∑ i, weight ((T i).probe f)) + Fintype.card I * (5 * distance f g) := by
  have h := sum_le_sum (s := univ) fun i _ => (T i).masked_bound f g lin
  rw [← mul_sum, sum_add_distrib] at h
  have single (a : ℕ) : (∑ _ : I, a) = Fintype.card I * a := by simp
  rw [single] at h
  exact h

/-- Both failure events are contained in overall rejection. They need
not be disjoint: the proof never adds their probabilities as a lower bound. -/
theorem seven_sound_at {g : Cube d → Bool} (lin : Linear g)
    (close : Fintype.card (Cube d) * distance f g ≤ rejects f)
    (gap : Fintype.card I ≤ 4 * weight (fun i => (T i).fault g)) :
    Fintype.card (Seed I d) ≤ 24 * (seven d I).verifier.rejected T f := by
  let N := Fintype.card (Cube d)
  let M := Fintype.card I
  let E := ∑ i, weight ((T i).probe f)
  let R := (seven d I).verifier.rejected T f
  have a : M * (N * distance f g) ≤ R :=
    (Nat.mul_le_mul_left _ close).trans (blr_le T f)
  have b : E * N ≤ R := probes_le T f
  have c : N * weight (fun i => (T i).fault g) ≤ E + M * (5 * distance f g) :=
    trial_sum T f lin
  calc
    _ = M * (N * N) := by rw [Fintype.card_prod, Fintype.card_prod]
    _ ≤ 4 * weight (fun i => (T i).fault g) * (N * N) :=
      Nat.mul_le_mul_right _ gap
    _ = 4 * (N * weight (fun i => (T i).fault g)) * N := by ring
    _ ≤ 4 * (E + M * (5 * distance f g)) * N :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 c)
    _ = 4 * (E * N) + 20 * (M * (N * distance f g)) := by ring
    _ ≤ 24 * R := by omega

theorem seven_sound
    (gap : ∀ g : Cube d → Bool, Linear g →
      Fintype.card I ≤ 4 * weight (fun i => (T i).fault g)) :
    Fintype.card (Seed I d) ≤ 24 * (seven d I).verifier.rejected T f := by
  obtain ⟨g, lin, close⟩ := soundness f
  exact seven_sound_at T f lin close (gap g lin)

end DeltaCircuit.Interactive.PCP.Hadamard
