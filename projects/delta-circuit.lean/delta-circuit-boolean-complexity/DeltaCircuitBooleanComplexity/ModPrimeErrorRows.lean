import DeltaCircuitBooleanComplexity.ModPrimeProbeDegree

namespace DeltaCircuit.BooleanComplexity.ModPrime

open Finset MvPolynomial

variable {p q m r : Nat} [Fact p.Prime]

/-- Aggregate all probes reaching the same input, before charging for an error. -/
noncomputable def fiberWeight (hq : 2 ≤ q) (a : Nat) (w : Slice m r → ZMod p)
    (v : Finset (Fin m)) (x : Fin (m+(q-1)) → Bool) : ZMod p :=
  ∑ t : Slice m r, if probe hq a t.val v = x then w t else 0

theorem sum_fiberWeight (hq : 2 ≤ q) (a : Nat) (w : Slice m r → ZMod p)
    (v : Finset (Fin m)) (F : (Fin (m+(q-1)) → Bool) → ZMod p) :
    ∑ x, fiberWeight hq a w v x * F x =
      ∑ t : Slice m r, w t * F (probe hq a t.val v) := by
  simp only [fiberWeight, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_eq_single (probe hq a t.val v)]
  · simp
  · intro x _ ne
    rw [ite_eq_right (Ne.symm ne), zero_mul]
  · exact fun h => (h (mem_univ _)).elim

theorem fiberWeight_off (hq : 2 ≤ q) (a : Nat) (w : Slice m r → ZMod p)
    (v : Finset (Fin m)) (x : Fin (m+(q-1)) → Bool) (off : readLeft m (q-1) x ≠ v) :
    fiberWeight hq a w v x = 0 := by
  apply sum_eq_zero
  intro t _
  have ne : probe hq a t.val v ≠ x := by
    intro eq
    apply off
    rw [← eq, readLeft_probe]
  rw [ite_eq_right ne]

noncomputable def errorRows (hq : 2 ≤ q) (a : Nat) (P : Poly p (Fin (m+(q-1))))
    (w : Slice m r → ZMod p) (x : {x // error (modGate q) P x}) : ZMod p :=
  fiberWeight hq a w (readLeft m (q-1) x.val) x.val

/-- Equality of the records implies equality of the weighted approximation
defects for each prefix separately. No correctness is assumed on an error. -/
theorem defect_eq (hq : 2 ≤ q) (a : Nat) (P : Poly p (Fin (m+(q-1))))
    {w z : Slice m r → ZMod p} (same : errorRows hq a P w = errorRows hq a P z)
    (v : Finset (Fin m)) :
    (∑ t : Slice m r, w t * (residueBit p q (a + (v \ t.val).card) -
      sampled hq a t.val v P)) =
    (∑ t : Slice m r, z t * (residueBit p q (a + (v \ t.val).card) -
      sampled hq a t.val v P)) := by
  let F := fun x : Fin (m+(q-1)) → Bool =>
    bit p (modGate q x) - eval (fun i => bit p (x i)) P
  have eq : ∑ x, fiberWeight hq a w v x * F x = ∑ x, fiberWeight hq a z v x * F x := by
    refine sum_congr rfl fun x _ => ?_
    by_cases bad : error (modGate q) P x
    · by_cases h : readLeft m (q-1) x = v
      · subst v
        exact congrArg (· * F x) (congrFun same ⟨x, bad⟩)
      · rw [fiberWeight_off hq a w v x h, fiberWeight_off hq a z v x h]
    · have zero : F x = 0 := sub_eq_zero.mpr (not_ne_iff.mp bad).symm
      rw [zero, mul_zero, mul_zero]
  rw [sum_fiberWeight, sum_fiberWeight] at eq
  simpa only [F, sampled, probe_response] using eq

end DeltaCircuit.BooleanComplexity.ModPrime
