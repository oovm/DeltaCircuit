import DeltaCircuitAlgebraicComplexity.ValiantGridRobustBlock
import DeltaCircuitAlgebraicComplexity.ValiantGridLengthBound

/-! Read physical length at scale one. Each nonzero summand pays at
least one before repricing, so the old weight also controls the count. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal Placement Placement.Directions
variable {d : ℕ} {K A : Type} [Field K] [Fintype A] {c p r L : ℝ}
  {x : Format (Arena d) K} {f : Tensor (Arena d) A K}

theorem Supply.scale_one (h : Supply d K c x p) (hc : 0 < c) :
    1 ≤ p ∧ Supply d K 1 x (Real.exp (c * Real.log p)) := by
  have nonneg : 0 ≤ c * Real.log p := by
    have left : 0 ≤ sideLog false x := by
      let := x.finite
      exact Cut.log_nonneg (wall d false) x.data
    have right : 0 ≤ sideLog true x := by
      let := x.finite
      exact Cut.log_nonneg (wall d true) x.data
    have t : 0 ≤ toll x := add_nonneg left (mul_nonneg
      (sub_nonneg.mpr (reach_lt_one d).le) right)
    exact nonneg_of_mul_nonneg_right (t.trans (h.toll_le hc))
      (Real.log_pos (by norm_num : (1:ℝ) < 2))
  refine ⟨(Real.log_nonneg_iff h.pos).mp (nonneg_of_mul_nonneg_right nonneg hc),?_⟩
  cases h with
  | target e =>
    rw [Real.log_exp,mul_div_cancel₀ _ hc.ne']
    simpa only [div_one] using (Supply.target (K := K) (c := 1) e)
  | diagonal g s fits =>
    rw [Real.log_exp,mul_div_cancel₀ _ hc.ne']
    simpa only [div_one] using (Supply.diagonal (K := K) (c := 1) g s fits)
  | link g a =>
    rw [Real.log_exp,mul_div_cancel₀ _ hc.ne']
    simpa only [div_one] using (Supply.link (K := K) (c := 1) g a)

theorem Stock.scale_one (h : Stock d K c x p) (hc : 0 < c) :
    1 ≤ p ∧ Stock d K 1 x (Real.exp (c * Real.log p)) := by
  induction h with
  | empty => rw [Real.log_one,mul_zero,Real.exp_zero]; exact ⟨le_rfl,.empty⟩
  | push s a ih =>
    obtain ⟨low,buy⟩ := a.scale_one hc
    rw [Real.log_mul a.pos.ne' s.pos.ne',mul_add,Real.exp_add]
    exact ⟨one_le_mul_of_one_le_of_one_le low ih.1,.push ih.2 buy⟩

theorem Flat.common_scale (h : Flat d K c A f r) (hc : 0 < c)
    (cap : r ≤ Real.exp (L/c)) :
    ∃ k : ℕ, (k:ℝ) ≤ r ∧ Capped d K 1 A (Real.exp L) f k := by
  induction h with
  | zero => exact ⟨0,by simp,.zero⟩
  | @term v p a s loc =>
    obtain ⟨low,buy⟩ := s.scale_one hc
    refine ⟨1,by simpa using low,.term ⟨_,buy,loc⟩ ?_⟩
    apply Real.exp_le_exp.mpr
    rw [mul_comm,← le_div_iff₀ hc]
    exact (Real.log_le_iff_le_exp s.pos).mpr cap
  | plus a b ia ib =>
    obtain ⟨i,li,ci⟩ := ia ((le_add_of_nonneg_right b.nonneg).trans cap)
    obtain ⟨j,lj,cj⟩ := ib ((le_add_of_nonneg_left a.nonneg).trans cap)
    exact ⟨i+j,by rw [Nat.cast_add]; exact add_le_add li lj,.plus ci cj⟩

theorem Expanded.common_scale (h : Expanded c x r) (hc : 0 < c)
    (cap : r ≤ Real.exp (L/c)) :
    ∃ k : ℕ, (k:ℝ) ≤ r ∧ UnderCap 1 x (Real.exp L) k := by
  let := x.finite
  exact Flat.common_scale (A := x.alphabet) h hc cap

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
