import DeltaCircuitInteractive.PCPViewPolynomial
import DeltaCircuitInteractive.PCPCircuitInstance

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset Cloud

variable {P : Type} {d q t : ℕ}

open Coins

/-- The initial circuit has three incidences per equation, including the
output equation. The first alphabet reduction is independent of the input. -/
def initialFactor := 3 * 2^(3 + 8 + 4*(8*8)) * 9

def coefficient (D : ℕ) := initialFactor * (2 * (1728*3))^D

def edgeCoefficient := coefficient (bits growth)

private theorem size_arithmetic (a D m : ℕ) :
    ((m+1)*3 * a * 9) * (2*(1728*((m+1)*3)))^D =
      (3*a*9 * (2*(1728*3))^D) * (m+1)^(D+1) := by
  rw [show 2*(1728*((m+1)*3)) = 2*(1728*3)*(m+1) by ring, mul_pow, pow_succ]
  ring

private theorem size_bound {m D y : ℕ}
    (h : y ≤ Fintype.card (Link (CircuitSAT.Problem.Check m) 8) *
      (2 * (1728 * ((m+1)*3)))^D) :
    y ≤ coefficient D * (m+1)^(D+1) := by
  rw [link_count, show Fintype.card (CircuitSAT.Problem.Check m) = (m+1)*3 by
    simp [CircuitSAT.Problem.Check, Fintype.card_prod]] at h
  unfold coefficient initialFactor
  exact h.trans_eq (size_arithmetic _ D m)

/-- An existential constant-gap instance. No running time for choosing
the expansion permutations is asserted here. -/
theorem circuit_gap {σ : GateSpecification Bool Bool} {m : ℕ} (C : CircuitSAT.Problem σ m) :
    ∃ (X Y : Type) (_fv : Fintype X) (_fr : Fintype Y) (F : Instance X Y 512),
      0 < Fintype.card Y ∧
      Fintype.card Y ≤ edgeCoefficient * (m+1)^(bits growth + 1) ∧
      (Sat F ↔ C.Sat) ∧ (¬ C.Sat → Far F 1 thresholdDen) := by
  have init : 0 < Fintype.card (Link (CircuitSAT.Problem.Check m) 8) := by
    rw [link_count, C.initial_size.2]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (by decide))
      (pow_pos (by decide) _)) (by decide)
  have bpos := Nat.mul_pos (by decide : 0 < 1728)
    (Nat.mul_pos (Nat.succ_pos m) (by decide : 0 < 3))
  obtain ⟨X, Y, fv, fr, F, pos, card, sat, gap⟩ :=
    polynomial_gap (shrink C.initial) init bpos
  refine ⟨X, Y, fv, fr, F, pos, ?_, sat.trans ((shrink_iff C.initial).trans C.initial_iff),
    fun bad => gap (shrink_far C.initial (C.initial_far bad))⟩
  exact size_bound (m := m) (D := bits growth) card

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
