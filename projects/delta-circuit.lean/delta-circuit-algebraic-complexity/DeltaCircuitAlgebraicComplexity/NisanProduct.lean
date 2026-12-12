import DeltaCircuitAlgebraicComplexity.NisanLayer
import DeltaCircuit.BudgetWitness

namespace DeltaCircuit.AlgebraicComplexity.Nisan

variable {σ K : Type} [Field K]

def scalar (a : K) : Series σ K
  | [] => a
  | _ :: _ => 0

/-- Cauchy product on words. The first term takes the empty prefix;
the recursion visits each remaining prefix exactly once. -/
def product (P Q : Series σ K) : Series σ K
  | [] => P [] * Q []
  | x :: w => P [] * Q (x :: w) + product (fun u => P (x :: u)) Q w

theorem product_scalar (a : K) (Q : Series σ K) :
    product (scalar a) Q = a • Q := by
  funext w
  induction w generalizing a with
  | nil => rfl
  | cons x w ih =>
    rw [product]
    have zero : (fun u => scalar a (x :: u)) = (scalar 0 : Series σ K) := by
      funext u
      cases u <;> rfl
    rw [zero, ih]
    simp [scalar, Pi.smul_apply]

variable [DecidableEq σ]

def letter (x : σ) : Series σ K
  | [y] => if x = y then 1 else 0
  | _ => 0

theorem product_letter_left (x y : σ) (P : Series σ K) (w : List σ) :
    product (letter x) P (y :: w) = if x = y then P w else 0 := by
  have eq : (fun u => (letter x : Series σ K) (y :: u)) =
      scalar (if x = y then 1 else 0) := by
    funext u
    cases u <;> rfl
  rw [product, eq, product_scalar]
  by_cases h : x = y <;> simp [letter, h]

theorem product_letter_right (x y : σ) (P : Series σ K) (w : List σ) :
    product P (letter x) (w ++ [y]) = if x = y then P w else 0 := by
  induction w generalizing P with
  | nil =>
    simp only [List.nil_append, product, letter, mul_zero, add_zero]
    split <;> simp
  | cons z w ih =>
    rw [List.cons_append, product, ih]
    have dead : (letter x : Series σ K) (z :: (w ++ [y])) = 0 := by
      cases w <;> rfl
    rw [dead, mul_zero, zero_add]

def wrap (x : σ) (P : Series σ K) := product (product (letter x) P) (letter x)

theorem wrap_eval (x y z : σ) (P : Series σ K) (w : List σ) :
    wrap x P (y :: (w ++ [z])) = if x = z then (if x = y then P w else 0) else 0 := by
  unfold wrap
  rw [← List.cons_append, product_letter_right, product_letter_left]

theorem wrap_short (x : σ) (P : Series σ K) (w : List σ) (short : w.length < 2) :
    wrap x P w = 0 := by
  match w with
  | [] => simp [wrap, product, letter]
  | [z] => simp [wrap, product, letter]
  | _ :: _ :: _ => simp at short

end DeltaCircuit.AlgebraicComplexity.Nisan
