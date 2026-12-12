import DeltaCircuitInteractive.PCPExpansionCounting

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion.Seed

open Finset

private theorem central {k : ℕ} (hk : 5 ≤ k) : 3^k ≤ (2*k).choose k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have eq : (2*k+1).choose (k+1) = (2*k+1).choose k := by
      rw [← Nat.choose_symm (show k ≤ 2*k+1 by omega), show 2*k+1-k = k+1 by omega]
    have step := Nat.choose_mul_succ_eq (2*k) k
    rw [show 2*k+1-k = k+1 by omega] at step
    rw [pow_succ, Nat.mul_succ 2 k, Nat.choose_succ_succ, eq]
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 3 ih)).trans
    rw [Nat.add_mul, ← step]
    exact (Nat.mul_assoc _ _ _).le.trans (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega))

private theorem quarter {m k : ℕ} (h : 4*m ≤ 5*k) : (m.choose k)^4 ≤ 13^k := by
  by_cases hk : k ≤ m
  · have term : m.choose k * 4^k ≤ 5^m := by
      have H := single_le_sum (f := fun i => 4^i * 1^(m-i) * m.choose i)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hk))
      have z := add_pow (4 : ℕ) 1 m
      simp only [Nat.cast_id, one_pow, mul_one] at z H
      rw [Nat.mul_comm]
      exact H.trans_eq z.symm
    have bound : 5^(4*m) ≤ (13 * 4^4)^k :=
      (Nat.pow_le_pow_right (by decide : 0 < 5) h).trans (by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by decide) k)
    rw [Nat.mul_comm 4 m, pow_mul] at bound
    have r := (Nat.pow_le_pow_left term 4).trans bound
    rw [mul_pow, mul_pow, ← pow_mul 4, ← pow_mul 4, Nat.mul_comm k 4] at r
    exact Nat.le_of_mul_le_mul_right r (by positivity)
  · simp [Nat.choose_eq_zero_of_lt (by omega : m < k)]

/-- Enough slack to pay for the choice of the source and the extra
destinations, with a summable remainder for each nonempty size. -/
theorem seven_images {m n k : ℕ} (h : 4*m ≤ 5*k) (small : 2*k ≤ n) :
    2^k * (m.choose k)^7 ≤ (n.choose k)^5 := by
  by_cases hk : 5 ≤ k
  · have four := quarter h
    have one : m.choose k ≤ 2^k := by
      have H := four.trans (Nat.pow_le_pow_left (show 13 ≤ 2^4 by decide) k)
      rw [← pow_mul, Nat.mul_comm 4 k, pow_mul] at H
      exact le_of_not_gt fun gt => (Nat.pow_lt_pow_left gt (by decide : 4 ≠ 0)).not_ge H
    calc
      _ = 2^k * ((m.choose k)^4 * (m.choose k)^3) := by ring
      _ ≤ 2^k * (13^k * (2^k)^3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul four
        (Nat.pow_le_pow_left one _))
      _ = (2 * (13 * 2^3))^k := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k 3]
      _ ≤ (3^5)^k := Nat.pow_le_pow_left (by decide) _
      _ = (3^k)^5 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left ((central hk).trans (Nat.choose_le_choose k small)) _
  · refine (Nat.mul_le_mul_left (2^k) (Nat.pow_le_pow_left
      (Nat.choose_le_choose k (show m ≤ 5*k/4 by omega)) 7)).trans ?_
    refine le_trans ?_ (Nat.pow_le_pow_left (Nat.choose_le_choose k small) 5)
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl <;> decide

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion.Seed
