import DeltaCircuitAlgebraicComplexity.ValiantGridStockBuckets

/-! One cell per rounded expenditure profile suffices uniformly in the
power and in the output tensor. The selectors are paid from the slack. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k n : ℕ} {K : Type} [Field K] {L δ α : ℝ} {u : Format (Arena d) K}

theorem selector_budget (ha : 0 < α) (hn : 2/α ≤ n)
    (few : (k:ℝ) < Real.exp (α/2 * Real.log 2 * n)) :
    k ≤ 2 ^ ⌊α*n⌋₊ := by
  have two := (div_le_iff₀ ha).mp hn
  have step := Nat.lt_floor_add_one (α*n)
  have le : α/2*n ≤ (⌊α*n⌋₊ : ℝ) := by linarith
  have cmp := mul_le_mul_of_nonneg_right le (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  rw [mul_right_comm] at few
  have bound := few.le.trans (Real.exp_le_exp.mpr cmp)
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)] at bound
  exact_mod_cast bound

theorem constant_branches (K : Type) [Field K] (hd : 0 < d) (L : ℝ)
    (hδ : 0 < δ) :
    ∃ C N : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ n ≥ N, ∀ k : ℕ, 0 < k →
      (k:ℝ) < Real.exp (ε*n) → ∀ u : Format (Arena d) K,
      UnderCap 1 u (Real.exp (L*n)) k → UnderCap 1 u (Real.exp ((L+δ)*n)) C := by
  obtain ⟨q,bit⟩ := global_tag K hd
  let D := Fintype.card (Kind d K)
  let b := |Real.log q| + D + 1
  have hb : 0 < b := by unfold b; positivity
  let a := δ / b
  have ha : 0 < a := div_pos hδ hb
  obtain ⟨m,hm⟩ := exists_nat_gt (L/a)
  obtain ⟨N,hN⟩ := exists_nat_gt (2/a)
  refine ⟨Fintype.card (Cells d K m),N,a/2 * Real.log 2,
    mul_pos (half_pos ha) (Real.log_pos (by norm_num)),?_⟩
  intro n hn k hk few u cap
  have big := hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast hn)
  have pos : (0:ℝ) < n := lt_trans (by positivity) big
  obtain ⟨_,_,src⟩ := indexed_sources cap
  obtain ⟨_,s,le⟩ := src ⟨0,hk⟩
  have hL : 0 ≤ L*n := Real.one_le_exp_iff.mp ((s.scale_one zero_lt_one).1.trans le)
  have mesh : L*n ≤ (m:ℝ)*(a*n) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_lt_iff₀ ha).mp hm).le pos.le
  have grouped := cap.bucket bit (selector_budget ha big.le few) hL (mul_pos ha pos) mesh
  let := u.finite
  apply Capped.enlarge (A := u.alphabet) (x := u.data) grouped
  have eq : b * a = δ := mul_div_cancel₀ _ hb.ne'
  have cost : (⌊a*n⌋₊ : ℝ) * Real.log q ≤ a*n*|Real.log q| :=
    mul_le_mul (Nat.floor_le (mul_pos ha pos).le) (le_abs_self _) (by
      obtain ⟨_,t,_⟩ := bit
      exact Real.log_nonneg (t.scale_one zero_lt_one).1) (mul_pos ha pos).le
  rw [← Real.exp_log bit.pos,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  rw [← eq]
  unfold b
  change _ + (L*n + (D:ℝ)*(a*n)) ≤ _
  linarith only [cost,mul_pos ha pos]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
