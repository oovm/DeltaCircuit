import DeltaCircuitInteractive.PCPWalkPaths

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion

open Finset

open Walk

private theorem decay_aux (s : ℕ) (hs : 0 < s) (k : ℕ) :
    (s+k) * (s-1)^k ≤ s * s^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step : (s+(k+1))*(s-1) ≤ (s+k)*s := by
      nlinarith only [Nat.sub_add_cancel hs, Nat.zero_le k]
    rw [pow_succ, pow_succ, ← Nat.mul_assoc s,
      Nat.mul_comm ((s-1)^k) (s-1), ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ step).trans
      ((Nat.mul_right_comm _ _ _).le.trans (Nat.mul_le_mul_right _ ih))

theorem decay_sixteen {s k : ℕ} (hs : 0 < s) (hk : 15*s ≤ k) :
    16 * (s-1)^k ≤ s^k := by
  apply Nat.le_of_mul_le_mul_left _ hs
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (show s*16 ≤ s+k by omega)).trans (decay_aux s hs k)

private theorem fourth {A B x y : ℕ} (ha : 0 < A) (low : 16*B ≤ A)
    (h : A * sqGap x y ≤ B * y^2) : 3*y ≤ 4*x := by
  have sq : (4*(y-x))^2 ≤ y^2 := by
    apply Nat.le_of_mul_le_mul_left _ ha
    calc
      _ = 16 * (A * (y-x)^2) := by ring
      _ ≤ 16 * (A * sqGap x y) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
      _ ≤ 16 * (B * y^2) := Nat.mul_le_mul_left _ h
      _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ low
  have le : 4*(y-x) ≤ y := by
    by_contra! gt
    exact (not_lt_of_ge sq) (Nat.pow_lt_pow_left gt (by decide))
  omega

private theorem escape_count {A B n a b D e : ℕ} (ha : 0 < A) (low : 16*B ≤ A)
    (partition : a+b = n) (small : a ≤ b)
    (h : A * sqGap (n*e) (a*(D*b)) ≤ B*D^2*(a*(n-a))*(b*(n-b))) :
    3 * D * a ≤ 8 * e := by
  rcases Nat.eq_zero_or_pos n with z | pos
  · have : a = 0 := by omega
    simp [this]
  rw [show n-a = b by omega, show n-b = a by omega,
    show B*D^2*(a*b)*(b*a) = B*(a*(D*b))^2 by ring] at h
  have le := fourth ha low h
  apply Nat.le_of_mul_le_mul_left _ pos
  nlinarith only [le, Nat.mul_le_mul_right (3*D*a) (show n ≤ 2*b by omega)]

/-- The walk length depends on the degree and the cut constant only.
Parallel ports are counted separately, even at a fixed endpoint. -/
theorem escape {P : Type} [Fintype P] {d q k c t : ℕ} (G : Regular P d q)
    (hd : 0 < d) (hc : 0 < c) (half : k+k = d) (hold : Holds G k)
    (exp : CutBound G.step c) (long : 15 * scale d c ≤ t)
    (S : P → Bool) (small : weight S ≤ weight (fun x => !S x)) :
    3 * d^t * weight S ≤ 8 * between G S (fun x => !S x) t := by
  have pos := scale_pos hd hc
  refine escape_count (pow_pos pos t) (decay_sixteen pos long) ?_ small
    (mixing_sets G hd hc half hold exp S (fun x => !S x) t)
  rw [weight, weight, ← sum_add_distrib]
  refine (sum_congr rfl (g := fun _ => 1) ?_).trans (by simp)
  intro x _
  cases S x <;> rfl

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion
