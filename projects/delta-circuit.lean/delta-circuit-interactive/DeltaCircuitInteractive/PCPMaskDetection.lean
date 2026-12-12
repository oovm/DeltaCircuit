import DeltaCircuitInteractive.BLRDistance
import Mathlib.Data.Fintype.Prod

namespace DeltaCircuit.Interactive.PCP.Hadamard

open Finset BLR

variable {I J : Type} {n m : ℕ}

def bit (b : Bool) : ℕ := if b then 1 else 0

def weight [Fintype I] (f : I → Bool) : ℕ := ∑ x, bit (f x)

theorem weight_pair [Fintype I] [Fintype J] (f : I × J → Bool) :
    weight f = ∑ x, weight (fun y => f (x,y)) := by
  unfold weight
  rw [Fintype.sum_prod_type]

theorem weight_mono [Fintype I] {f g : I → Bool} (h : ∀ i, f i = true → g i = true) :
    weight f ≤ weight g := by
  apply sum_le_sum
  intro i _
  by_cases hi : f i = true
  · rw [h i hi, hi]
  · simp [bit, hi]

/-- Pair every mask with its translate by a direction of nonzero response. -/
theorem linear_half {f : Cube n → Bool} (lin : Linear f)
    (u : Cube n) (hu : f u = true) : Fintype.card (Cube n) = 2 * weight f := by
  have perm : (∑ x, bit (f (shift x u))) = weight f :=
    Equiv.sum_comp (translate u) (fun x => bit (f x))
  calc
    _ = ∑ _ : Cube n, (1 : ℕ) := by simp
    _ = ∑ x, (bit (f x) + bit (f (shift x u))) := by
      refine sum_congr rfl fun x _ => ?_
      rw [lin, hu]
      cases f x <;> rfl
    _ = _ := by rw [sum_add_distrib, perm, two_mul]; rfl

/-- A nonzero column detects at least half the row masks. Each detected
row then exposes an error on half the column masks. -/
theorem bilinear_quarter {f : Cube n → Cube m → Bool}
    (left : ∀ y, Linear (fun x => f x y)) (right : ∀ x, Linear (f x))
    (u : Cube n) (v : Cube m) (hit : f u v = true) :
    Fintype.card (Cube n × Cube m) ≤ 4 * weight (fun p : Cube n × Cube m => f p.1 p.2) := by
  have row (x : Cube n) : bit (f x v) * Fintype.card (Cube m) ≤ 2 * weight (f x) := by
    cases h : f x v with
    | false => simp [bit]
    | true => simpa [bit] using (linear_half (right x) v h).le
  have count := sum_le_sum (s := univ) fun x _ => row x
  rw [← sum_mul, ← mul_sum] at count
  rw [Fintype.card_prod, linear_half (left v) u hit, weight_pair, mul_assoc]
  refine (Nat.mul_le_mul_left 2 count).trans ?_
  rw [← mul_assoc]
  exact le_rfl

end DeltaCircuit.Interactive.PCP.Hadamard
