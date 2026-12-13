import DeltaCircuitAlgebraicComplexity.ValiantGridRadialSupply

/-! Every threshold in the active radial interval sees all demands.
One stock covers the entire interval, so the loss is one logarithm of k. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open MeasureTheory Terminal
variable {d k N : ℕ} {K : Type} [Field K] {c B : ℝ}

theorem radial_level (K : Type) [Field K] {t : ℝ} (ht : t ∈ Set.Ioc 0 (radialSpan d))
    (e : Fin d) : levelRank (radial d) t (demand K e) = 2 := by
  classical
  let S := fun i : Site d => i = .inr (e,false) ∨ i = .inr (e,true)
  have mem : ∃ i, S i := ⟨_,Or.inl rfl⟩
  have cut : splitsSites 0 S (radial d) t :=
    ⟨⟨_,Or.inl rfl,ht.1⟩,⟨_,Or.inr rfl,not_lt.mpr ht.2⟩⟩
  unfold demand
  rw [signal_level K 0 mem,ite_eq_left cut]

theorem radial_full (K : Type) [Field K] {t : ℝ} (ht : t ∈ Set.Ioc 0 (radialSpan d))
    (N : ℕ) : levelRank (radial d) t (copies (fullBlock d K) N) = 2^(d*N) := by
  have one (l : List (Fin d)) : levelRank (radial d) t (block K l) = 2^l.length := by
    induction l with
    | nil => exact Cut.unit_value _ K
    | cons e l ih =>
      rw [block,levelRank_pair_eq,radial_level K ht,ih,List.length_cons,pow_succ']
  rw [levelRank_copies,fullBlock,one,List.length_finRange,pow_mul]

theorem radial_floor {z : Format (Arena d) K} {u : ℝ}
    (a : Scans (radial d) z u) (hk : 0 < k)
    (b : Handles (fun _ => false) z (copies (fullBlock d K) N) k) :
    radialSpan d * ((d:ℝ) * N - Real.log k / Real.log 2) ≤ u := by
  let I := Set.Ioc 0 (radialSpan d)
  let v : ℝ := (d:ℝ) * N - Real.log k / Real.log 2
  have span : 0 ≤ radialSpan d := by linarith [(radial_bounds d).1,reach_lt_one d]
  have int : Integrable (I.indicator (fun _ => v)) volume := by
    unfold I
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (by simp)
  have eq : (∫ t, I.indicator (fun _ => v) t) = radialSpan d * v := by
    unfold I
    rw [integral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul,
      Real.volume_real_Ioc_of_le span,sub_zero]
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← a.total,← eq]
  apply integral_mono int a.integrable
  intro t
  let := z.finite
  let cut := Equiv.sumCompl fun i => radial d i < t
  by_cases ht : t ∈ I
  · rw [Set.indicator_of_mem ht]
    have le := b (radial d) t (radial_aligned d t)
    rw [radial_full K ht] at le
    have pos : (0:ℝ) < levelRank (radial d) t z := by exact_mod_cast Cut.positive cut a.nz
    have log := Real.log_le_log (show (0:ℝ) < ↑((2:ℕ)^(d*N)) by positivity) (Nat.cast_le.mpr le)
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul,Nat.cast_mul,
      Real.log_mul (by positivity) pos.ne'] at log
    change (d:ℝ) * N - Real.log k / Real.log 2 ≤
      Real.log (levelRank (radial d) t z) / Real.log 2
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ lp]
    linarith only [log]
  · rw [Set.indicator_of_notMem ht]
    exact div_nonneg (Cut.log_nonneg cut z.data) lp.le

theorem radial_length_bound (hc : 0 < c)
    (h : UnderCap c (copies (fullBlock d K) N) B k) :
    radialSpan d * ((d:ℝ) * N - Real.log k / Real.log 2) ≤ c * Real.log B := by
  obtain ⟨z,p,s,le,b⟩ := ((full_targets d K c).copies N).orientation_stock h (fun _ => false)
  obtain ⟨_,a,u⟩ := s.radial_scan hc
  exact (radial_floor a (block_terms_pos hc h) b).trans
    (u.trans (mul_le_mul_of_nonneg_left (Real.log_le_log s.pos le) hc.le))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
