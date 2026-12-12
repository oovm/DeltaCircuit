import DeltaCircuitInteractive.PCPCircuitGraph
import Mathlib.Tactic.Ring

namespace DeltaCircuit.Interactive.PCP.CircuitSAT.Problem

/-- Union bound for hitting the one failing tape, in integer form. -/
theorem one_failure_bound (m t : ℕ) :
    (m+1) * (m+1)^t ≤ (m+1) * m^t + t * (m+1)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have one := Nat.mul_le_mul_left (m+1) (Nat.pow_le_pow_left (Nat.le_succ m) t)
    calc
      _ = (m+1) * (m+1)^t * (m+1) := by ring
      _ ≤ ((m+1) * m^t + t * (m+1)^t) * (m+1) := Nat.mul_le_mul_right _ ih
      _ = ((m+1) * m^(t+1) + t * (m+1)^(t+1)) + (m+1) * m^t := by ring
      _ ≤ ((m+1) * m^(t+1) + t * (m+1)^(t+1)) + (m+1) * (m+1)^t :=
        Nat.add_le_add_left one _
      _ = _ := by ring

variable {σ : GateSpecification Bool Bool} {m : ℕ} (C : Problem σ m)

theorem repeated_no (unsat : ¬ C.Sat) (t : ℕ) :
    (((checker σ m).amplify t).graph C).indepNum = m^t := by
  rw [Strategy.amplify_indepNum, C.no_indepNum unsat]

/-- A fixed denominator and fixed number of independent repetitions
cannot give constant soundness for arbitrarily large no instances. -/
theorem rounds_needed (unsat : ¬ C.Sat) {a b t : ℕ} (gap : a < b)
    (soundness : b * (((checker σ m).amplify t).graph C).indepNum ≤ a * (m+1)^t) :
    (b-a) * (m+1) ≤ b*t := by
  rw [C.repeated_no unsat] at soundness
  have first := Nat.mul_le_mul_left b (one_failure_bound m t)
  have second := Nat.mul_le_mul_left (m+1) soundness
  have h : a * (m+1) * (m+1)^t + (b-a) * (m+1) * (m+1)^t ≤
      a * (m+1) * (m+1)^t + b*t * (m+1)^t := by
    calc
      _ = (a + (b-a)) * ((m+1) * (m+1)^t) := by ring
      _ = b * ((m+1) * (m+1)^t) := by rw [Nat.add_sub_of_le gap.le]
      _ ≤ b * ((m+1) * m^t + t * (m+1)^t) := first
      _ = (m+1) * (b * m^t) + b*t * (m+1)^t := by ring
      _ ≤ (m+1) * (a * (m+1)^t) + b*t * (m+1)^t := Nat.add_le_add_right second _
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left h) (Nat.pow_pos (Nat.succ_pos m))

end DeltaCircuit.Interactive.PCP.CircuitSAT.Problem
