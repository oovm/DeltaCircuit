import DeltaCircuitInteractive.PCPWalkDecay

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk

open Finset Cloud

variable {P : Type} {d e q : ℕ}

variable [Fintype P]

/-- Keep the unused geometric tail so that the induction closes with a constant
independent of the length of the walk. -/
private theorem accumulate (G : Regular P d q) (M : P × Fin d → Bool) {A : ℕ} (ha : 0 < A)
    (h : ∀ t : ℕ, A^t * (Fintype.card P * joint G M M t) ≤
      A^t * (weight M * (d^t * weight M)) +
        (A-1)^t * (d^t * (weight M * (Fintype.card P*d)))) (t : ℕ) :
    let m := weight M
    let n := Fintype.card P
    A^t * (n*d * cross G M t) + A * (A-1)^t * d^t * m * (n*d) ≤
      A^t * d^t * m * (t*m + A*(n*d)) := by
  dsimp only
  induction t with
  | zero => simp [cross, localVisits, visits, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  | succ t ih =>
    rw [cross_succ, pow_succ A, pow_succ (A-1), pow_succ d]
    have tail := congrArg (fun z => A * (A-1)^t * d^t * d * weight M * (Fintype.card P*d) * z)
      (Nat.sub_add_cancel (show 1 ≤ A from ha))
    nlinarith only [Nat.mul_le_mul_left (A*d) ih, Nat.mul_le_mul_left (A*d) (h t), tail]

theorem cross_upper (G : Regular P d q) {k c : ℕ} (hd : 0 < d) (hc : 0 < c)
    (half : k+k = d) (hold : Holds G k) (exp : CutBound G.step c)
    (M : P × Fin d → Bool) (t : ℕ) :
    Fintype.card P*d * cross G M t ≤
      d^t * weight M * (t * weight M + 2 * scale d c * (Fintype.card P*d)) := by
  have ha := Nat.mul_pos (by decide : 0 < 2) (scale_pos hd hc)
  have h := accumulate G M ha (joint_upper G hd hc half hold exp M) t
  apply Nat.le_of_mul_le_mul_left _ (pow_pos ha t)
  exact ((Nat.le_add_right _ _).trans h).trans_eq (by ring)

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk
