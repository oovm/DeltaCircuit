import DeltaCircuitInteractive.PCPWalkVisits

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk

open Finset Cloud

variable {P : Type} {d e q : ℕ}

variable [Fintype P]

def squares (G : Regular P d q) (M : P × Fin d → Bool) (t : ℕ) :=
  ∑ x, ∑ w, visits G M t x w ^ 2

/-- Ordered pairs in which the first step is marked and a later step is marked. -/
def cross (G : Regular P d q) (M : P × Fin d → Bool) (t : ℕ) :=
  ∑ x, incoming G M x * localVisits G M t x

theorem cross_succ (G : Regular P d q) (M : P × Fin d → Bool) (t : ℕ) :
    cross G M (t+1) = d * cross G M t + joint G M M t := by
  simp only [cross, localVisits_last, joint_eq, Nat.mul_add, sum_add_distrib]
  rw [mul_sum]
  exact congrArg (· + _) (sum_congr rfl fun x _ => Nat.mul_left_comm _ _ _)

theorem cross_eq (G : Regular P d q) (M : P × Fin d → Bool) (t : ℕ) :
    cross G M t = ∑ x, ∑ i, bit (M (x,i)) * localVisits G M t (G.step i x) := by
  simp only [cross, incoming, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (G.step i)]
  simp only [Equiv.symm_apply_apply]

private theorem split_square (b : Bool) (z : ℕ) :
    (bit b + z)^2 = bit b + 2 * (bit b * z) + z^2 := by
  cases b <;> simp [bit]
  ring

theorem squares_succ (G : Regular P d q) (M : P × Fin d → Bool) (t : ℕ) :
    squares G M (t+1) = d^t * weight M + 2 * cross G M t + d * squares G M t := by
  have h := sum_congr (show (univ : Finset P) = univ from rfl)
    fun x _ => split_visits G M t x (fun z => z^2)
  simp only [split_square, sum_add_distrib, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_fin, smul_eq_mul, ← mul_sum] at h
  rw [transport G (fun x => ∑ w, visits G M t x w ^ 2)] at h
  rw [cross_eq, weight, Fintype.sum_prod_type]
  exact h

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk
