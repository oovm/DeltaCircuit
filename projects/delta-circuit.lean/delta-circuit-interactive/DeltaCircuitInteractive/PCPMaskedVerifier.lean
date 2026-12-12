import DeltaCircuitInteractive.PCPMaskedTrial
import DeltaCircuitInteractive.PCPWireTest

namespace DeltaCircuit.Interactive.PCP.Hadamard

open BLR Finset

variable {I : Type} {d : ℕ}

abbrev Seed (I : Type) (d : ℕ) := I × Cube d × Cube d

/-- BLR reads z, t, z+t. The other four reads recover differences at z. -/
def seven (d : ℕ) (I : Type) : Strategy (I → Trial d) (Cube d) (Seed I d) 7 where
  plan T s :=
    let Q := T s.1
    let z := s.2.1
    let t := s.2.2
    Schedule.fixed [z, t, shift z t, shift z Q.a, shift z Q.b, shift z Q.c, shift z Q.e]
  read T s bits := match bits with
    | [z, t, zt, a, b, c, e] =>
      ((z != zt) == t) && !(T s.1).bad (z != a) (z != b) (z != c) (z != e)
    | _ => false
  bound _ _ := le_rfl

variable (T : I → Trial d) (f : Cube d → Bool)

theorem seven_accept (i : I) (z t : Cube d) :
    (seven d I).verifier.accept T (i,z,t) f =
      (accepts f z t && !(T i).probe f z) := by
  simp only [Strategy.verifier, seven, Schedule.fixed_answers]
  rfl

theorem seven_perfect (lin : Linear f) (ok : ∀ i, (T i).fault f = false) :
    ∀ s, (seven d I).verifier.accept T s f = true := by
  rintro ⟨i,z,t⟩
  rw [seven_accept, (T i).probe_exact f lin, ok, (accepts_iff f z t).mpr (lin z t)]
  rfl

variable [Fintype I]

theorem blr_le : Fintype.card I * rejects f ≤ (seven d I).verifier.rejected T f := by
  have single : (∑ _ : I, rejects f) = Fintype.card I * rejects f := by simp
  rw [← single, Verifier.rejected, Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [Fintype.sum_prod_type, rejects]
  refine sum_le_sum fun z _ => sum_le_sum fun t _ => ?_
  rw [seven_accept]
  cases accepts f z t <;> cases (T i).probe f z <;> decide

theorem probes_le :
    (∑ i, weight ((T i).probe f)) * Fintype.card (Cube d) ≤
      (seven d I).verifier.rejected T f := by
  rw [Verifier.rejected, Fintype.sum_prod_type, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Fintype.sum_prod_type, weight, sum_mul]
  refine sum_le_sum fun z _ => ?_
  have const : (∑ _ : Cube d, bit ((T i).probe f z)) =
      bit ((T i).probe f z) * Fintype.card (Cube d) := by simp [mul_comm]
  rw [← const]
  refine sum_le_sum fun t _ => ?_
  rw [seven_accept]
  cases accepts f z t <;> cases (T i).probe f z <;> decide

end DeltaCircuit.Interactive.PCP.Hadamard
