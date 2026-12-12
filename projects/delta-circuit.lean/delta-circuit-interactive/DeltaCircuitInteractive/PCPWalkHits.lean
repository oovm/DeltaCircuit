import DeltaCircuitInteractive.PCPWalkMoments

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk

open Finset Cloud

variable {P : Type} {d e q : ℕ}

variable [Fintype P]

/-- For p the marked fraction, a uniform walk of length t hits a mark with
probability at least tp / (1 + 4B + tp), without an independence hypothesis. -/
theorem hit_rate (G : Regular P d q) {k c : ℕ} (hd : 0 < d) (hc : 0 < c)
    (half : k+k = d) (hold : Holds G k) (exp : CutBound G.step c)
    (M : P × Fin d → Bool) (t : ℕ) :
    Fintype.card P * d^t * (t * weight M) ≤
      hits G M t * ((1 + 4 * scale d c) * (Fintype.card P*d) + t * weight M) := by
  have h := second_moment G hd hc half hold exp M t
  have u := hits_cauchy G M t
  have f := first_moment G M t
  rcases Nat.eq_zero_or_pos (t * d^t * weight M) with zero | pos
  · rw [show Fintype.card P * d^t * (t * weight M) =
        Fintype.card P * (t * d^t * weight M) by ring, zero, Nat.mul_zero]
    exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = Fintype.card P * (t * d^t * weight M)^2 := by ring
    _ = Fintype.card P * d^2 * (totalVisits G M t)^2 := by rw [← f]; ring
    _ ≤ Fintype.card P * d^2 * (hits G M t * squares G M t) := Nat.mul_le_mul_left _ u
    _ = hits G M t * (Fintype.card P * d^2 * squares G M t) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h
    _ = _ := by ring

/-- A fixed denominator suffices in both the linear and saturated regimes. -/
theorem hit_min (G : Regular P d q) {k c : ℕ} (hd : 0 < d) (hc : 0 < c)
    (half : k+k = d) (hold : Holds G k) (exp : CutBound G.step c)
    (M : P × Fin d → Bool) (t : ℕ) :
    Fintype.card P * d^t * min (t * weight M) (Fintype.card P*d) ≤
      hits G M t * ((2 + 4 * scale d c) * (Fintype.card P*d)) := by
  have h := hit_rate G hd hc half hold exp M t
  rcases le_total (t * weight M) (Fintype.card P*d) with small | large
  · rw [min_eq_left small]
    exact h.trans (Nat.mul_le_mul_left _ (by nlinarith only [small]))
  rw [min_eq_right large]
  rcases Nat.eq_zero_or_pos (t * weight M) with zero | pos
  · rw [Nat.eq_zero_of_le_zero (large.trans_eq zero), Nat.mul_zero]
    exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = Fintype.card P*d * (Fintype.card P * d^t * (t * weight M)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left (Fintype.card P*d) h
    _ ≤ _ := by
      nlinarith only [Nat.mul_le_mul_left
        (Fintype.card P*d * hits G M t * (1 + 4 * scale d c)) large]

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk
