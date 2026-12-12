import DeltaCircuitInteractive.PCPWalkSquares

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk

open Finset Cloud

variable {P : Type} {d e q : ℕ}

/-- A rational majorant for the square root of the variance contraction factor. -/
private theorem root_factor {B : ℕ} (hb : 0 < B) :
    (2*B)^2 * (B-1) ≤ (2*B-1)^2 * B := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ B from hb)
  rw [show 2*(1+b)-1 = 1+2*b by omega, Nat.add_sub_cancel_left]
  nlinarith

private theorem linearize {B a b v t : ℕ} (hb : 0 < B)
    (h : B^t * sqGap a b ≤ (B-1)^t * v^2) :
    (2*B)^t * a ≤ (2*B)^t * b + (2*B-1)^t * v := by
  have h0 : B^t * (a-b)^2 ≤ (B-1)^t * v^2 :=
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans h
  have h1 := Nat.pow_le_pow_left (root_factor hb) t
  rw [mul_pow _ (B-1) t, mul_pow _ B t, ← pow_mul (2*B) 2 t, ← pow_mul (2*B-1) 2 t,
    Nat.mul_comm 2 t, pow_mul, pow_mul] at h1
  have h2 : ((2*B)^t * (a-b))^2 ≤ ((2*B-1)^t * v)^2 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hb t)
    nlinarith only [Nat.mul_le_mul_left (((2*B)^t)^2) h0, Nat.mul_le_mul_right (v^2) h1]
  have h3 : (2*B)^t * (a-b) ≤ (2*B-1)^t * v := by
    by_contra! bad
    have strict (x y : ℕ) (hxy : x < y) : x^2 < y^2 := by nlinarith
    exact (not_lt_of_ge h2) (strict _ _ bad)
  rw [Nat.mul_sub] at h3
  omega

variable [Fintype P]

theorem joint_upper (G : Regular P d q) {k c : ℕ} (hd : 0 < d) (hc : 0 < c)
    (half : k+k = d) (hold : Holds G k) (exp : CutBound G.step c)
    (M : P × Fin d → Bool) (t : ℕ) :
    let A := 2 * scale d c
    let m := weight M
    let n := Fintype.card P
    A^t * (n * joint G M M t) ≤
      A^t * (m * (d^t * m)) + (A-1)^t * (d^t * (m * (n*d))) := by
  have h := mixing_checks G hd hc half hold exp M M t
  have l := linearize (a := Fintype.card P * joint G M M t)
    (b := weight M * (d^t * weight M))
    (v := d^t * (weight M * (Fintype.card P * d - weight M)))
    (t := t) (scale_pos hd hc) (h.trans_eq (by ring))
  exact l.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))) _)

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk
