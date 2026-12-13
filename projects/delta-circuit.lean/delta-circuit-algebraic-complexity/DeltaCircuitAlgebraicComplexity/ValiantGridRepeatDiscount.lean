import DeltaCircuitAlgebraicComplexity.ValiantGridSparseDiscount

/-! Combine arbitrary capped sums before applying a local decoder.
Copies and unused original wires can be grouped in one tensor format. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d i j k N : ℕ} {K A B : Type} [Field K] [Fintype A] [Fintype B]
  {c p q : ℝ} {x : Tensor (Arena d) A K} {y : Tensor (Arena d) B K}
  {u v : Format (Arena d) K}

theorem Capped.enlarge (h : Capped d K c A p x i) (le : p ≤ q) :
    Capped d K c A q x i := by
  induction h with
  | zero => exact .zero
  | term a t => exact .term a (t.trans le)
  | plus _ _ a b => exact .plus a b

theorem Capped.product (a : Capped d K c A p x i) (b : Capped d K c B q y j)
    (hq : 0 ≤ q) : Capped d K c (A × B) (p*q) (tensor x y) (i*j) := by
  induction a with
  | zero =>
    have eq : tensor (0 : Tensor (Arena d) A K) y = 0 := by funext z; simp [tensor]
    rw [eq,zero_mul]
    exact .zero
  | term h le =>
    rw [one_mul]
    exact (b.prefix_term h).enlarge (mul_le_mul_of_nonneg_right le hq)
  | @plus f g m n _ _ l r =>
    have eq : tensor (f+g) y = tensor f y + tensor g y := by
      funext z
      simp [tensor,add_mul]
    rw [eq,add_mul]
    exact .plus l r

theorem UnderCap.product (a : UnderCap c u p i) (b : UnderCap c v q j) (hq : 0 ≤ q) :
    UnderCap c (u.pair v) (p*q) (i*j) := by
  let := u.finite
  let := v.finite
  exact Capped.product (A := u.alphabet) (B := v.alphabet) (x := u.data) (y := v.data) a b hq

theorem UnderCap.join (a : UnderCap c (copies u i) p k)
    (b : UnderCap c (copies u j) q N) (hq : 0 ≤ q) :
    UnderCap c (copies u (i+j)) (p*q) (k*N) :=
  (a.product b hq).local_image (copies_join u i j)

theorem UnderCap.repeat_block (h : UnderCap c (copies u N) p k)
    (hp : 0 ≤ p) (m : ℕ) : UnderCap c (copies u (N*m)) (p^m) (k^m) := by
  induction m with
  | zero =>
    rw [mul_zero,pow_zero,pow_zero,copies]
    exact (Targets.empty (d := d) (K := K) (c := c)).stop le_rfl
  | succ m ih =>
    rw [Nat.mul_succ,pow_succ,pow_succ]
    exact ih.join h hp

theorem UnderCap.tile (h : UnderCap c (copies u N) (Real.exp p) k)
    (t : Targets d K c u (Real.exp q)) (n : ℕ) :
    UnderCap c (copies u n) (Real.exp (p*(n/N : ℕ) + q*(n%N : ℕ))) (k^(n/N)) := by
  have a := h.repeat_block (Real.exp_pos _).le (n/N)
  have b := (t.copies (n%N)).stop le_rfl
  have cap := a.join b (pow_pos (Real.exp_pos q) _).le
  rw [Nat.div_add_mod,mul_one,← Real.exp_nat_mul,← Real.exp_nat_mul,
    ← Real.exp_add,mul_comm _ p,mul_comm _ q] at cap
  exact cap

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
