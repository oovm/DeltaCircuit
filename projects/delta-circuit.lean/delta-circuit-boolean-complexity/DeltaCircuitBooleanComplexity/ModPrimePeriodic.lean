import DeltaCircuitBooleanComplexity.ModPrimeDifference

/-! The cyclic shift form of the distinct-modulus obstruction. -/

namespace DeltaCircuit.BooleanComplexity.ModPrime

open Finset

variable {p q n : Nat} [Fact p.Prime]

/-- The alternating response, indexed by an external weight offset. -/
def cyclicResponse (p : Nat) (s : Finset (Fin n)) (f : Nat → ZMod p) (a : Nat) : ZMod p :=
  ∑ v ∈ s.powerset, (-1 : ZMod p) ^ v.card * f (a + v.card)

theorem cyclicResponse_insert (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s)
    (f : Nat → ZMod p) (a : Nat) :
    cyclicResponse p (insert i s) f a =
      cyclicResponse p s (fun j => f j - f (j+1)) a := by
  unfold cyclicResponse
  rw [sum_powerset_insert hi, ← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  have miss : i ∉ v := fun h => hi (mem_powerset.mp hv h)
  rw [card_insert_of_notMem miss, pow_succ, ← Nat.add_assoc, mul_neg_one,
    neg_mul, mul_sub, sub_eq_add_neg]

/-- A constant first difference around a q-cycle sums to q times that
constant. It vanishes whenever q is nonzero in the coefficient field. -/
theorem constant_of_constant_step (hq : (q : ZMod p) ≠ 0) (f : Nat → ZMod p)
    (period : ∀ a, f (a+q) = f a)
    (step : ∀ a, f a - f (a+1) = f 0 - f (0+1)) :
    ∀ a, f a = f 0 := by
  have tel (a : Nat) : f 0 - f a = a * (f 0 - f (0+1)) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← ih, ← step a, sub_add_sub_cancel]
  have h := tel q
  rw [show f q = f 0 by simpa using period 0, sub_self] at h
  have z := (mul_eq_zero.mp h.symm).resolve_left hq
  intro a
  have eq := tel a
  rw [z, mul_zero] at eq
  exact (sub_eq_zero.mp eq).symm

/-- If every translated response vanishes, the original periodic function
was constant. This includes the empty face as a base case. -/
theorem constant_of_cyclic_zero (hq : (q : ZMod p) ≠ 0) (s : Finset (Fin n))
    (f : Nat → ZMod p) (period : ∀ a, f (a+q) = f a)
    (zero : ∀ a, cyclicResponse p s f a = 0) :
    ∀ a, f a = f 0 := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    simp [cyclicResponse] at zero
    exact fun a => (zero a).trans (zero 0).symm
  | @insert i s hi ih =>
    apply constant_of_constant_step hq f period
    apply ih (fun j => f j - f (j+1))
    · intro a
      rw [period, show a + q + 1 = a + 1 + q by omega, period]
    · intro a
      rw [← cyclicResponse_insert s i hi]
      exact zero a

def residueBit (p q a : Nat) : ZMod p := if q ∣ a then 1 else 0

omit [Fact p.Prime] in
theorem residue_period (a : Nat) : residueBit p q (a+q) = residueBit p q a := by
  simp [residueBit, Nat.dvd_add_self_right]

theorem residue_response_ne (hq : 2 ≤ q) (diff : ¬ p ∣ q) (s : Finset (Fin n)) :
    ∃ a, cyclicResponse p s (residueBit p q) a ≠ 0 := by
  by_contra! zero
  have nz : (q : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff q p).mp diff
  have h := constant_of_cyclic_zero nz s (residueBit p q) residue_period zero 1
  have no : ¬ q ∣ 1 := fun h => by have := Nat.le_of_dvd Nat.zero_lt_one h; omega
  simp [residueBit, no] at h

end DeltaCircuit.BooleanComplexity.ModPrime
