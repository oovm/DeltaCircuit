import DeltaCircuitAlgebraicComplexity.ValiantGridEventualDiscount

/-! Reprice a fixed decomposition without changing any matrices or
summand count. A power floor bounds the count at every tighter cap. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k n : ℕ} {K A : Type} [Field K] [Fintype A] {c p L δ η : ℝ}
  {z : Format (Arena d) K} {x : Tensor (Arena d) A K}

theorem Supply.reprice (h : Supply d K 1 z p) (c : ℝ) :
    Supply d K c z (Real.exp (Real.log p / c)) := by
  cases h <;> rw [Real.log_exp,div_one] <;> constructor
  assumption

theorem Stock.reprice (h : Stock d K 1 z p) (c : ℝ) :
    Stock d K c z (Real.exp (Real.log p / c)) := by
  induction h with
  | empty => rw [Real.log_one,zero_div,Real.exp_zero]; exact .empty
  | push s a ih =>
    rw [Real.log_mul a.pos.ne' s.pos.ne',add_div,Real.exp_add]
    exact .push ih (a.reprice c)

theorem Capped.reprice (h : Capped d K 1 A (Real.exp L) x k) (hc : 0 < c) :
    Capped d K c A (Real.exp (L/c)) x k := by
  induction h with
  | zero => exact .zero
  | term s le =>
    obtain ⟨z,buy,dec⟩ := s
    exact .term ⟨z,buy.reprice c,dec⟩ (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp buy.pos).mpr le) hc.le))
  | plus _ _ a b => exact .plus a b

theorem UnderCap.reprice_weight (h : UnderCap 1 z (Real.exp L) k) (hc : 0 < c) :
    ∃ r, Expanded c z r ∧ r ≤ k * Real.exp (L/c) := by
  let := z.finite
  exact (Capped.reprice (A := z.alphabet) h hc).weight

theorem PowerFloor.branches (h : PowerFloor c (fullBlock d K) (blockRate d c η))
    (hc : 0 < c)
    (cap : UnderCap 1 (copies (fullBlock d K) n) (Real.exp ((2*d-δ)*n)) k) :
    Real.exp ((δ-η)/c*n) ≤ k := by
  obtain ⟨r,e,le⟩ := cap.reprice_weight hc
  have low := (h n r e).trans le
  rw [blockRate_pow] at low
  apply le_of_mul_le_mul_right _ (Real.exp_pos (((2*d-δ)*n)/c))
  rw [← Real.exp_add]
  convert low using 2
  ring

theorem Tests.no_sparse {F : Gauge (Arena d) K} (hc : 0 < c) (t : Tests (F.cost c hc.le))
    (δ : ℝ) (n : ℕ) : ¬ SparseDiscount d K δ (δ/c) n := by
  have floor : PowerFloor c (fullBlock d K) (blockRate d c 0) := by
    simp only [blockRate,neg_zero,zero_div,Real.exp_zero,mul_one]
    exact fun i _ e => (flat_iff_forward.mpr ((forward_iff_gauge hc).mpr
      ⟨F,t⟩)) ((full_targets d K c).copies i) e
  rintro ⟨k,lt,cap⟩
  exact lt.not_ge (by simpa only [sub_zero] using floor.branches hc cap)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
