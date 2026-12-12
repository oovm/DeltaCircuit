import DeltaCircuitInteractive.PCPWalkContraction

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk

open Finset Cloud

variable {P : Type} {d e q : ℕ}

variable [Fintype P]

private theorem cauchy (u v : P → ℤ) :
    (∑ i, u i * v i)^2 ≤ (∑ i, u i ^ 2) * (∑ i, v i ^ 2) := by
  have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    show 2 * ((u i * v i) * (u j * v j)) ≤ u i ^ 2 * v j ^ 2 + v i ^ 2 * u j ^ 2 by
      nlinarith only [sq_nonneg (u i * v j - u j * v i)]
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at h
  nlinarith only [h]

private def diff (f : P → ℕ) (p : P × P) : ℤ := (f p.1 : ℤ) - f p.2

private theorem diff_product (f g : P → ℕ) :
    ∑ p, diff f p * diff g p =
      2 * ((Fintype.card P : ℤ) * ↑(∑ x, f x * g x) - ↑(∑ x, f x) * ↑(∑ x, g x)) := by
  rw [Fintype.sum_prod_type]
  push_cast
  have expand (x y : P) : diff f (x,y) * diff g (x,y) =
      (f x : ℤ) * g x + (f y : ℤ) * g y - (f x : ℤ) * g y - (g x : ℤ) * f y := by
    unfold diff
    dsimp
    ring
  simp only [expand, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  simp only [← mul_sum, ← sum_mul]
  ring

private theorem diff_square (f : P → ℕ) :
    ∑ p, diff f p ^ 2 = 2 * (variance f : ℤ) := by
  simp only [sq, diff_product]
  have h := congrArg (fun z : ℕ => (z : ℤ)) (variance_add f)
  push_cast at h ⊢
  simp only [← sq]
  nlinarith only [h]

theorem covariance (f g : P → ℕ) :
    sqGap (Fintype.card P * ∑ x, f x * g x) ((∑ x, f x) * ∑ x, g x) ≤
      variance f * variance g := by
  have h := cauchy (diff f) (diff g)
  rw [diff_product, diff_square, diff_square] at h
  have hgap := congrArg (fun z : ℕ => (z : ℤ)) (sqGap_identity
    (Fintype.card P * ∑ x, f x * g x) ((∑ x, f x) * ∑ x, g x))
  apply Int.ofNat_le.mp
  push_cast at hgap h ⊢
  nlinarith only [hgap, h]

theorem mixing_correlation (G : Regular P d q) {k c : ℕ} (hd : 0 < d) (hc : 0 < c)
    (half : k+k = d) (hold : Holds G k) (exp : CutBound G.step c) (f g : P → ℕ) (t : ℕ) :
    scale d c ^ t * sqGap (Fintype.card P * ∑ x, f x * propagate G g t x)
      ((∑ x, f x) * (d^t * ∑ x, g x)) ≤
      (scale d c - 1)^t * (d^t)^2 * variance f * variance g := by
  have h := covariance f (propagate G g t)
  rw [propagate_mass] at h
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [Nat.mul_left_comm]
  exact (Nat.mul_le_mul_left _ (mixing_variance G hd hc half hold exp g t)).trans_eq (by ring)

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk
