import DeltaCircuitInteractive.PCPWalkCross

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk

open Finset Cloud

variable {P : Type} {d e q : ℕ}

variable [Fintype P]

/-- The second moment is bounded by the square of the mean plus a term linear
in the mean. Clearing denominators also covers walks on the empty graph. -/
theorem second_moment (G : Regular P d q) {k c : ℕ} (hd : 0 < d) (hc : 0 < c)
    (half : k+k = d) (hold : Holds G k) (exp : CutBound G.step c)
    (M : P × Fin d → Bool) (t : ℕ) :
    let n := Fintype.card P
    let m := weight M
    n*d^2 * squares G M t ≤ t * d^t * m * ((1 + 4 * scale d c) * (n*d) + t*m) := by
  dsimp only
  induction t with
  | zero => simp [squares, visits]
  | succ t ih =>
    rw [squares_succ, pow_succ d t]
    have step := cross_upper G hd hc half hold exp M t
    nlinarith only [Nat.mul_le_mul_left d ih, Nat.mul_le_mul_left (2*d) step,
      Nat.zero_le (d * d^t * weight M ^ 2)]

def hits (G : Regular P d q) (M : P × Fin d → Bool) (t : ℕ) :=
  weight (fun p : P × (Fin t → Fin d) => decide (0 < visits G M t p.1 p.2))

private theorem support_bound {X : Type} [Fintype X] (z : X → ℕ) :
    (∑ x, z x)^2 ≤ weight (fun x => decide (0 < z x)) * ∑ x, z x ^ 2 := by
  let s := univ.filter (fun x => 0 < z x)
  have hs : weight (fun x => decide (0 < z x)) = s.card := by
    simp only [s, weight, card_filter, bit, decide_eq_true_eq]
  have he (f : ℕ → ℕ) (hf : f 0 = 0) : (∑ x ∈ s, f (z x)) = ∑ x, f (z x) := by
    unfold s
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split
    · rfl
    · next h => rw [Nat.eq_zero_of_not_pos h, hf]
  have h := variance_add (fun x : ↥s => z x)
  have h1 : ∑ x : ↥s, z x = ∑ x, z x := by
    rw [← attach_eq_univ, sum_attach]
    exact he (fun n => n) rfl
  have h2 : ∑ x : ↥s, z x ^ 2 = ∑ x, z x ^ 2 := by
    rw [← attach_eq_univ, sum_attach s (fun x => z x ^ 2)]
    exact he (fun n => n^2) rfl
  rw [Fintype.card_coe, h1, h2] at h
  rw [hs]
  exact (Nat.le_add_left _ _).trans_eq h

theorem hits_cauchy (G : Regular P d q) (M : P × Fin d → Bool) (t : ℕ) :
    (totalVisits G M t)^2 ≤ hits G M t * squares G M t := by
  have h := support_bound (fun p : P × (Fin t → Fin d) => visits G M t p.1 p.2)
  simp only [Fintype.sum_prod_type] at h
  exact h

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk
