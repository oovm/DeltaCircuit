import DeltaCircuitInteractive.PCPCloudAssembly
import Mathlib.Data.Nat.Choose.Sum

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion

open Finset

theorem many_sets {n k : ℕ} (h : 2*k ≤ n) : 2^k ≤ n.choose k := by
  refine le_trans ?_ (Nat.choose_le_choose k h)
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ 2 k, Nat.choose_succ_succ]
    have eq : (2*k+1).choose (k+1) = (2*k+1).choose k := by
      rw [← Nat.choose_symm (show k ≤ 2*k+1 by omega)]
      rw [show 2*k+1-k = k+1 by omega]
    rw [eq, ← two_mul, Nat.mul_comm (2^k)]
    exact Nat.mul_le_mul_left 2 (ih.trans (Nat.choose_le_succ _ _))

theorem fewer_sets {n t k : ℕ} (ht : t ≤ k) (hk : 2*k ≤ n) :
    n.choose t ≤ n.choose k := by
  induction k, ht using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- Keep the union bound integral: the k-th term in (16+1)^m
controls how many k-sets fit inside a slightly larger container. -/
theorem few_images {m k : ℕ} (h : 16*m ≤ 17*k) : (m.choose k)^2 ≤ 2^k := by
  by_cases hk : k ≤ m
  · have term : m.choose k * 16^k ≤ 17^m := by
      have H := single_le_sum (f := fun i => 16^i * 1^(m-i) * m.choose i)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hk))
      have z := add_pow (16 : ℕ) 1 m
      simp only [Nat.cast_id, one_pow, mul_one] at z H
      rw [Nat.mul_comm]
      exact H.trans_eq z.symm
    have bound : 17^(16*m) ≤ (2^8 * 16^16)^k :=
      (Nat.pow_le_pow_right (by decide : 0 < 17) h).trans (by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by decide) k)
    rw [Nat.mul_comm 16 m, pow_mul] at bound
    have r := (Nat.pow_le_pow_left term 16).trans bound
    rw [mul_pow, mul_pow, ← pow_mul 16, ← pow_mul 16, Nat.mul_comm k 16] at r
    have t := Nat.le_of_mul_le_mul_right r (by positivity)
    rw [show 16 = 2*8 by rfl, pow_mul, ← pow_mul 2, Nat.mul_comm 8 k, pow_mul] at t
    exact le_of_not_gt fun hn => (Nat.pow_lt_pow_left hn (by decide : 8 ≠ 0)).not_ge t
  · simp [Nat.choose_eq_zero_of_lt (by omega : m < k)]

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion
