import DeltaCircuitAlgebraicComplexity.ValiantFormulaBuckets
import DeltaCircuitAlgebraicComplexity.NisanVBP

/-! At a fixed path length, an arbitrarily large width can absorb all
profile overhead. The exponent lost from the splice test is independent
of the length. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live

def baseCharge (A k d : ℕ) := A * (7*(d+1)+1)^k

theorem fits (A k d n : ℕ) :
    A * (sizeIndex (List.range (d+1)) (Fin (2^n)) + 1)^k ≤
      2^(baseCharge A k d + 2*k*n) := by
  rw [sizeIndex,List.length_range,Fintype.card_fin]
  have one : 1 ≤ ((2:ℕ)^n)^2 := Nat.one_le_pow _ _ (by positivity)
  calc
    _ ≤ A * ((7*(d+1)+1) * (2^n)^2)^k := by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      nlinarith only [one]
    _ = baseCharge A k d * 2^(2*k*n) := by
      rw [mul_pow,← mul_assoc,← pow_mul,← pow_mul,show n*(2*k) = 2*k*n by ring]
      rfl
    _ ≤ _ := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

def overhead (B k d m : ℕ) :=
  2^((d+1)*(d+1)) * (4*B+8*k+2)^d * 2^(4*B+2) * m.choose (8*k+1)

theorem cost_bound (B k d m n : ℕ) :
    allowance d (B+2*k*n) * m.choose (8*k+1) ≤
      overhead B k d m * (n+1)^d * 2^(8*k*n) := by
  unfold allowance groupBound overhead
  rw [Nat.add_sub_cancel]
  have le : 4*(B+2*k*n)+2 ≤ (4*B+8*k+2)*(n+1) := by nlinarith
  have pow : 2^(4*(B+2*k*n)+2) = 2^(4*B+2)*2^(8*k*n) := by
    rw [← pow_add]
    congr 1
    ring
  rw [pow]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le d)))).trans ?_
  rw [mul_pow]
  exact le_of_eq (by ring)

/-- The choice works beyond any requested width and for any given
length. The length can therefore be fixed after the budget degree. -/
theorem scale (A k d m W : ℕ) :
    ∃ w t : ℕ, W < w ∧ A * (sizeIndex (List.range (d+1)) (Fin w) + 1)^k ≤ 2^t ∧
      allowance d t * m.choose (8*k+1) < w^(8*k+1) := by
  let B := baseCharge A k d
  let C := overhead B k d m
  obtain ⟨n,gap⟩ := Nisan.exponential_gap (C+W) d
  have big := Nat.mul_le_mul_left (C+W) (Nat.one_le_pow d (n+1) (Nat.succ_pos _))
  rw [mul_one] at big
  have step := Nat.mul_le_mul_right ((n+1)^d) (Nat.le_add_right C W)
  refine ⟨2^n,B+2*k*n,by omega,fits A k d n,?_⟩
  apply (cost_bound B k d m n).trans_lt
  have small : C*(n+1)^d < 2^n := by omega
  apply (Nat.mul_lt_mul_of_pos_right small (by positivity : 0 < (2:ℕ)^(8*k*n))).trans_le
  rw [← pow_add,← pow_mul,show n+8*k*n = n*(8*k+1) by ring]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live
