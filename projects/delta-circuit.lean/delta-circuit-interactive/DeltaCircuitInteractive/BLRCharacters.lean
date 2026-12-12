import DeltaCircuitInteractive.BLRTest
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace DeltaCircuit.Interactive.BLR

open Finset

variable {n : Nat}

def sign (b : Bool) : ℤ := if b then -1 else 1

theorem sign_injective : Function.Injective sign := by
  intro a b
  cases a <;> cases b <;> decide

theorem sign_xor (b c : Bool) : sign (b != c) = sign b * sign c := by
  cases b <;> cases c <;> decide

theorem sign_sq (b : Bool) : sign b * sign b = 1 := by
  cases b <;> decide

def character (a x : Cube n) : ℤ := ∏ i, sign (a i && x i)

theorem character_comm (a x : Cube n) : character a x = character x a := by
  unfold character
  exact prod_congr rfl fun i _ => congrArg sign (Bool.and_comm _ _)

theorem character_shift (a x y : Cube n) :
    character a (shift x y) = character a x * character a y := by
  unfold character
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  unfold shift
  cases a i <;> cases x i <;> cases y i <;> decide

theorem character_sq (a x : Cube n) : character a x * character a x = 1 := by
  unfold character
  rw [← prod_mul_distrib]
  exact prod_eq_one fun _ _ => sign_sq _

def parity (a x : Cube n) : Bool := decide (character a x = -1)

theorem sign_parity (a x : Cube n) : sign (parity a x) = character a x := by
  have h := character_sq a x
  have zero : (character a x - 1) * (character a x + 1) = 0 := by
    calc
      _ = character a x * character a x - 1 := by ring
      _ = 0 := by rw [h, sub_self]
  unfold parity
  rcases mul_eq_zero.mp zero with hi | hi
  · rw [sub_eq_zero.mp hi]
    decide
  · rw [show character a x = -1 by omega]
    decide

theorem parity_linear (a : Cube n) : Linear (parity a) := by
  intro x y
  apply sign_injective
  rw [sign_parity, sign_xor, sign_parity, sign_parity, character_shift]

def translate (v : Cube n) : Equiv.Perm (Cube n) where
  toFun a := shift a v
  invFun a := shift a v
  left_inv a := by
    funext i
    simp [shift]
  right_inv a := by
    funext i
    simp [shift]

/-- Flip a single coefficient of the mask to pair terms of opposite signs. -/
theorem character_cancel (x : Cube n) (i : Fin n) (hi : x i = true) :
    ∑ a, character a x = 0 := by
  let e : Cube n := fun j => decide (j = i)
  have neg : character x e = -1 := by
    unfold character
    rw [prod_eq_single i]
    · simp [e, hi, sign]
    · intro j _ h
      simp [e, h, sign]
    · exact fun h => (h (mem_univ _)).elim
  have h := Equiv.sum_comp (translate e) (fun a => character x a)
  change ∑ a, character x (shift a e) = ∑ a, character x a at h
  simp only [character_shift, neg, mul_neg_one, sum_neg_distrib] at h
  have eq : ∑ a, character a x = ∑ a, character x a :=
    sum_congr rfl fun a _ => character_comm a x
  rw [eq]
  omega

theorem character_orthogonal (x y : Cube n) :
    ∑ a, character a x * character a y =
      if x = y then (Fintype.card (Cube n) : ℤ) else 0 := by
  by_cases same : x = y
  · subst y
    simp [character_sq]
  · rw [ite_eq_right same]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp same
    simp_rw [← character_shift]
    exact character_cancel (shift x y) i (by simpa [shift] using hi)

end DeltaCircuit.Interactive.BLR
