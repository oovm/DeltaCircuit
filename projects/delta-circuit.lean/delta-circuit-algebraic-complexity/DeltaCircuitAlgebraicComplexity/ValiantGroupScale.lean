import DeltaCircuitAlgebraicComplexity.ValiantChainObstruction

/-! Fix the number of matrix slots before growing the state space.
Then the loss from adding groups is an arbitrarily small prescribed
fraction of the state width, even with the coarse shape count. -/

namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Scale

def width (u : ℕ) := 2^u
def states (u : ℕ) := 2^width u
def exponent (k u : ℕ) := (3*k+1)*width u
def loss (m u : ℕ) := m*m + (u+u)*m
def threshold (A k m L : ℕ) :=
  4 + A + (7*m+1) + (4*(3*k+1)+2) + L*(m*m+2*m)

private theorem square {u : ℕ} (hu : 4 ≤ u) : u*u ≤ 2^u := by
  induction u, hu using Nat.le_induction with
  | base => decide
  | succ u hu ih =>
    rw [pow_succ, Nat.succ_mul, Nat.mul_succ]
    have h := Nat.mul_le_mul_right u hu
    omega

theorem loss_le {A k m L u : ℕ} (hu : threshold A k m L ≤ u) :
    L * loss m u ≤ width u := by
  unfold threshold at hu
  have one : 1 ≤ u := by omega
  calc
    _ ≤ L * ((m*m+2*m)*u) := by
      apply Nat.mul_le_mul_left
      have h := Nat.mul_le_mul_left (m*m) one
      rw [Nat.mul_one] at h
      unfold loss
      rw [Nat.add_mul (m*m), show (u+u)*m = 2*m*u by ring]
      exact Nat.add_le_add_right h _
    _ = L*(m*m+2*m)*u := (Nat.mul_assoc _ _ _).symm
    _ ≤ u*u := Nat.mul_le_mul_right _ (by omega)
    _ ≤ width u := square (by omega)

theorem groups_le {A k m L u : ℕ} (hu : threshold A k m L ≤ u) :
    groupBound m (exponent k u) ≤ 2^loss m u := by
  unfold threshold at hu
  have wide : u ≤ width u := Nat.lt_two_pow_self.le
  have c : 4*(3*k+1)+2 ≤ width u := by omega
  have factor : 4*exponent k u+2 ≤ 2^(u+u) := by
    rw [pow_add]
    change _ ≤ width u * width u
    refine le_trans ?_ (Nat.mul_le_mul_right (width u) c)
    unfold exponent
    rw [Nat.add_mul (4*(3*k+1)) 2, Nat.mul_assoc 4 (3*k+1)]
    omega
  unfold groupBound loss
  rw [pow_add, pow_mul (2 : ℕ) (u+u)]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left factor (m-1)).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.sub_le _ _)))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Scale
