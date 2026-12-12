import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.Finite.Basic

/-! Exact gates over the prime field, including degree bounds after composition. -/

namespace DeltaCircuit.BooleanComplexity.ModPrime

open MvPolynomial

variable {p : Nat} [Fact p.Prime] {σ ι : Type} [Fintype ι] {D : Nat}

abbrev Poly (p : Nat) (σ : Type) := MvPolynomial σ (ZMod p)

def bit (p : Nat) (b : Bool) : ZMod p := if b then 1 else 0

noncomputable def oneMinus (P : Poly p σ) : Poly p σ := 1 + C (-1) * P

@[simp] theorem eval_oneMinus (x : σ → ZMod p) (P : Poly p σ) :
    eval x (oneMinus P) = 1 - eval x P := by
  simp [oneMinus, sub_eq_add_neg]

theorem degree_oneMinus (P : Poly p σ) : (oneMinus P).totalDegree ≤ P.totalDegree := by
  refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_mul _ _).trans ?_))
  · simp
  · rw [totalDegree_C, Nat.zero_add]

theorem bit_not (b : Bool) : bit p (!b) = 1 - bit p b := by
  cases b <;> simp [bit]

/-- The zero indicator of a field element, also valid in characteristic two. -/
noncomputable def zeroTest (P : Poly p σ) : Poly p σ := oneMinus (P ^ (p - 1))

theorem eval_zeroTest (x : σ → ZMod p) (P : Poly p σ) :
    eval x (zeroTest P) = if eval x P = 0 then 1 else 0 := by
  rw [zeroTest, eval_oneMinus, map_pow]
  split
  · next h =>
    have hp : p.Prime := Fact.out
    rw [h, zero_pow (by have := hp.two_le; omega : p - 1 ≠ 0), sub_zero]
  · next h => rw [ZMod.pow_card_sub_one_eq_one h, sub_self]

theorem degree_zeroTest (P : Poly p σ) (bound : P.totalDegree ≤ D) :
    (zeroTest P).totalDegree ≤ (p - 1) * D :=
  (degree_oneMinus _).trans ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ bound))

/-- MOD accepts exactly at weights divisible by p. The index type is the
set of ports, so even repeated wires count with their correct multiplicity. -/
def modGate (p : Nat) (b : ι → Bool) : Bool :=
  decide (p ∣ ∑ i, (if b i then 1 else 0 : Nat))

noncomputable def modPoly (P : ι → Poly p σ) : Poly p σ := zeroTest (∑ i, P i)

theorem modPoly_correct (P : ι → Poly p σ) (x : σ → ZMod p) (b : ι → Bool)
    (inputs : ∀ i, eval x (P i) = bit p (b i)) :
    eval x (modPoly P) = bit p (modGate p b) := by
  have cast : (∑ i, bit p (b i)) =
      ((∑ i, (if b i then 1 else 0 : Nat) : Nat) : ZMod p) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by cases h : b i <;> simp [bit]
  rw [modPoly, eval_zeroTest, map_sum]
  simp only [inputs]
  rw [cast]
  simp only [ZMod.natCast_eq_zero_iff, bit, modGate, decide_eq_true_eq]

theorem modPoly_degree (P : ι → Poly p σ) (bound : ∀ i, (P i).totalDegree ≤ D) :
    (modPoly P).totalDegree ≤ (p - 1) * D :=
  degree_zeroTest _ (totalDegree_finsetSum_le fun i _ => bound i)

end DeltaCircuit.BooleanComplexity.ModPrime
