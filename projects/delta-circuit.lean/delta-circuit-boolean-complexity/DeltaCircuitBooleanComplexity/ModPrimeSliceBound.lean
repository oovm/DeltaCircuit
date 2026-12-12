import DeltaCircuitBooleanComplexity.ModPrimeMajority
import Mathlib.Tactic.Ring

namespace DeltaCircuit.BooleanComplexity.ModPrime

open Finset

/-- The loss in moving j steps from the middle is at most j²/m
times the middle coefficient. Keep both sides integral. -/
theorem slice_loss (m j : Nat) (room : j ≤ m) :
    (2*m).choose m * m ≤ (2*m).choose (m-j) * m + j*j * (2*m).choose m := by
  induction j with
  | zero => simp
  | succ j ih =>
    let B := (2*m).choose m
    let U := (2*m).choose (m-j)
    let V := (2*m).choose (m-(j+1))
    have middle (k : Nat) : (2*m).choose k ≤ B := by
      simpa [B, show 2*m / 2 = m by omega] using Nat.choose_le_middle k (2*m)
    have step : U * (m-j) = V * (m+(j+1)) := by
      have h := Nat.choose_succ_right_eq (2*m) (m-(j+1))
      rw [show m-(j+1)+1 = m-j by omega, show 2*m-(m-(j+1)) = m+(j+1) by omega] at h
      exact h
    have inc : U * m ≤ V * m + (2*j+1)*B := by
      calc
        _ = U * (m-j) + U*j := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        _ = V*m + V*(j+1) + U*j := by rw [step, Nat.mul_add]
        _ ≤ V*m + B*(j+1) + B*j :=
          Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ (middle _)) _)
            (Nat.mul_le_mul_right _ (middle _))
        _ = _ := by ring
    refine (ih (by omega)).trans ?_
    change U*m + j*j*B ≤ V*m + (j+1)*(j+1)*B
    exact (Nat.add_le_add_right inc (j*j*B)).trans (le_of_eq (by ring))

theorem slice_half (m j : Nat) (pos : 0 < m) (room : 2*j*j ≤ m) :
    (2*m).choose m ≤ 2 * (2*m).choose (m-j) := by
  have hj : j ≤ m := by
    by_cases h : j = 0
    · omega
    · exact (Nat.le_mul_of_pos_left j (show 0 < 2*j by omega)).trans room
  let B := (2*m).choose m
  let V := (2*m).choose (m-j)
  have h : B*m ≤ V*m + j*j*B := slice_loss m j hj
  have small : 2*(j*j*B) ≤ B*m := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm B m]
    exact Nat.mul_le_mul_right _ room
  apply Nat.le_of_mul_le_mul_right _ pos
  change B*m ≤ 2*V*m
  rw [Nat.mul_assoc]
  omega

/-- A slice at distance j ≤ √(m/2) contains at least a
1/(2(2m+1)) fraction of the cube. -/
theorem slice_fraction (m j : Nat) (pos : 0 < m) (room : 2*j*j ≤ m) :
    2 ^ (2*m) ≤ (2*m+1) * (2 * (2*m).choose (m-j)) := by
  rw [← Nat.sum_range_choose]
  calc
    _ ≤ ∑ _ ∈ range (2*m+1), 2 * (2*m).choose (m-j) := by
      apply sum_le_sum
      intro k _
      have h := Nat.choose_le_middle k (2*m)
      rw [show 2*m / 2 = m by omega] at h
      exact h.trans (slice_half m j pos room)
    _ = _ := by simp

variable {p t m : Nat} [Fact p.Prime] {c : BoolCircuit}

theorem Basis.majority_size (g : Basis p c) (port : Fin c.outputs.length)
    (computes : ComputesAt c port (majority c.inputs)) (inputs : c.inputs = 2*m)
    (ht : 1 ≤ t) (room : 2 * (t * (p - 1)) ^ c.depth * (t * (p - 1)) ^ c.depth ≤ m) :
    p ^ t ≤ c.size * (2 * (c.inputs + 1)) := by
  let D := (t * (p - 1)) ^ c.depth
  have hp : p.Prime := Fact.out
  have pos : 0 < D := Nat.pow_pos (Nat.mul_pos ht (by have := hp.two_le; omega))
  have rd : 2*D*D ≤ m := room
  have hD : D ≤ m := by
    have := Nat.le_mul_of_pos_left D (show 0 < 2*D by omega)
    omega
  obtain ⟨P, degree, bound⟩ := g.approximation port _ computes ht
  have low : c.inputs.choose (m-D) ≤ errors (majority c.inputs) P :=
    majority_errors P (by change P.totalDegree ≤ D at degree; omega) (by omega)
  have mass : 2 ^ c.inputs ≤ 2 * (c.inputs + 1) * errors (majority c.inputs) P := by
    have h : 2 ^ c.inputs ≤ (c.inputs + 1) * (2 * c.inputs.choose (m-D)) := by
      rw [inputs]
      exact slice_fraction m D (by omega) rd
    exact h.trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 low)).trans
      (by rw [← Nat.mul_assoc, Nat.mul_comm (c.inputs + 1)]))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ c.inputs from Nat.pow_pos (by decide))
  calc
    _ ≤ p ^ t * (2 * (c.inputs + 1) * errors (majority c.inputs) P) := Nat.mul_le_mul_left _ mass
    _ = (errors (majority c.inputs) P * p ^ t) * (2 * (c.inputs + 1)) := by ac_rfl
    _ ≤ _ := (Nat.mul_le_mul_right _ bound).trans (by rw [Nat.mul_right_comm])

end DeltaCircuit.BooleanComplexity.ModPrime
