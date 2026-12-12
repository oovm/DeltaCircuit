import DeltaCircuitInteractive.PCPWalkPaths

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk

open Finset Cloud

variable {P : Type} {d e q : ℕ}

def incoming (G : Regular P d q) (M : P × Fin d → Bool) (x : P) :=
  ∑ i, bit (M ((G.step i).symm x, i))

def outgoing (M : P × Fin d → Bool) (x : P) := ∑ i, bit (M (x,i))

variable [Fintype P]

theorem incoming_mass (G : Regular P d q) (M : P × Fin d → Bool) :
    ∑ x, incoming G M x = weight M := by
  simp only [incoming, weight, Fintype.sum_prod_type]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => Equiv.sum_comp (G.step i).symm (fun x => bit (M (x,i)))

theorem outgoing_mass (M : P × Fin d → Bool) :
    ∑ x, outgoing M x = weight M := by
  rw [weight, Fintype.sum_prod_type]
  rfl

/-- Two marked checks separated by exactly t intervening moves. -/
def joint (G : Regular P d q) (M N : P × Fin d → Bool) (t : ℕ) :=
  weight (fun p : (P × Fin d) × (Fin t → Fin d) × Fin d =>
    M p.1 && N (endpoint G t p.2.1 (G.step p.1.2 p.1.1), p.2.2))

theorem joint_eq (G : Regular P d q) (M N : P × Fin d → Bool) (t : ℕ) :
    joint G M N t = ∑ x, incoming G M x * propagate G (outgoing N) t x := by
  simp only [joint, weight, Fintype.sum_prod_type, incoming, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (G.step i)]
  refine sum_congr rfl fun x _ => ?_
  rw [Equiv.symm_apply_apply, count_paths, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [outgoing, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  cases M (x,i) <;> simp [bit]

private theorem degree_bound (v : Fin d → Bool) : (∑ i, bit (v i)) ≤ d := by
  have h := sum_le_sum (s := univ) (fun i _ => show bit (v i) ≤ 1 by cases v i <;> decide)
  simpa using h

private theorem degree_variance (f : P → ℕ) (h : ∀ x, f x ≤ d) :
    variance f ≤ (∑ x, f x) * (Fintype.card P * d - ∑ x, f x) := by
  have h2 := sum_le_sum (s := univ) fun x _ => Nat.mul_le_mul_right (f x) (h x)
  rw [← mul_sum] at h2
  rw [variance, Nat.mul_sub]
  simp only [sq]
  exact Nat.sub_le_sub_right ((Nat.mul_le_mul_left _ h2).trans_eq (by ring)) _

theorem mixing_checks (G : Regular P d q) {k c : ℕ} (hd : 0 < d) (hc : 0 < c)
    (half : k+k = d) (hold : Holds G k) (exp : CutBound G.step c)
    (M N : P × Fin d → Bool) (t : ℕ) :
    scale d c ^ t * sqGap (Fintype.card P * joint G M N t) (weight M * (d^t * weight N)) ≤
      (scale d c - 1)^t * (d^t)^2 * (weight M * (Fintype.card P * d - weight M)) *
        (weight N * (Fintype.card P * d - weight N)) := by
  have h := mixing_correlation G hd hc half hold exp (incoming G M) (outgoing N) t
  have a := degree_variance (d := d) (incoming G M)
    (fun x => degree_bound (fun i => M ((G.step i).symm x,i)))
  have b := degree_variance (d := d) (outgoing N) (fun x => degree_bound (fun i => N (x,i)))
  rw [← joint_eq, incoming_mass, outgoing_mass] at h
  rw [incoming_mass] at a
  rw [outgoing_mass] at b
  exact h.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ a) b)

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk
