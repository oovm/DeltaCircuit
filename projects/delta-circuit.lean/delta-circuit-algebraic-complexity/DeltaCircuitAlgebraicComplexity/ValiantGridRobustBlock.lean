import DeltaCircuitAlgebraicComplexity.ValiantGridPowerDual
import DeltaCircuitAlgebraicComplexity.ValiantGridRobustSeparation

/-! A loss linear in the power is permitted. An absence of approximate
prices therefore forces a strict rate gap, uniform in the price scale. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal Placement Placement.Directions
variable {d : ℕ} {K : Type} [Field K] {c δ : ℝ} {F : Gauge (Arena d) K}

def blockRate (d : ℕ) (c δ : ℝ) := Real.exp (2/c)^d * Real.exp (-δ/c)

theorem AdmissiblePrice.approx (hc : 0 < c) (pos : 0 ≤ δ) (a : AdmissiblePrice c F)
    (low : blockRate d c δ ≤ F.val (fullBlock d K)) :
    ApproxTests (F.cost c hc.le) δ where
  edge e := by
    have nz := signal_ne K (0 : Grid d)
      (s := fun i : Site d => i = .inr (e,false) ∨ i = .inr (e,true))
      ⟨.inr (e,false), Or.inl rfl⟩
    apply (F.le_cost_iff hc nz).mpr
    obtain ⟨z,t,s,loc,eq⟩ := complete_one K c e
    have ht := s.pos
    obtain ⟨v,buy,dec⟩ := s
    have bound : F.val z ≤ t := a.upper (buy.forward.map dec)
    have next : F.val (fullBlock d K) ≤ F.val (z.pair (demand K e)) := by
      let := (fullBlock d K).finite
      let := (z.pair (demand K e)).finite
      exact F.mono (x := (z.pair (demand K e)).data) (y := (fullBlock d K).data) loc
    rw [F.mul] at next
    change Real.exp ((2-δ)/c) ≤ F.val (demand K e)
    apply le_of_mul_le_mul_left _ ht
    have val : t * Real.exp ((2-δ)/c) = blockRate d c δ := by
      rw [blockRate,← eq, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [val]
    exact low.trans (next.trans (mul_le_mul_of_nonneg_right bound (F.seed.nonneg _)))
  diagonal g s fits := by
    apply le_trans _ (le_add_of_nonneg_right pos)
    exact (F.cost_le_iff hc (signal_ne K g (member_exists s fits))).mpr
      (a (.diagonal g s fits) (Real.exp_pos _))
  link g p := by
    apply le_trans _ (le_add_of_nonneg_right pos)
    exact (F.cost_le_iff hc (signal_ne K g
      (s := fun i : Site d => i = .inl (endpoint p) ∨ i = .inr p)
      ⟨.inr p, Or.inr rfl⟩)).mpr (a (.link g p) (Real.exp_pos _))

def RobustFloor (d : ℕ) (K : Type) [Field K] (c : ℝ) :=
  PowerFloor c (fullBlock d K) (blockRate d c (tolerance d / 2))

theorem RobustFloor.gauge (hc : 0 < c) (h : RobustFloor d K c) :
    ∃ F : Gauge (Arena d) K, ApproxTests (F.cost c hc.le) (tolerance d) := by
  have hp := tolerance_pos d
  have less : blockRate d c (tolerance d) < blockRate d c (tolerance d / 2) := by
    apply mul_lt_mul_of_pos_left _ (pow_pos (Real.exp_pos _) d)
    exact Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) hc)
  obtain ⟨F,a,low⟩ := PowerFloor.dual h (by unfold blockRate; positivity) less
  exact ⟨F,a.approx hc hp.le low⟩

theorem separation_of_robust_floor (h : ∀ M : ℕ, ∃ d : ℕ, M ≤ d ∧
    ∃ c : ℝ, 0 < c ∧ RobustFloor d K c) : VF K ⊂ VBP K := by
  apply separation_of_approx_gauge
  intro M
  obtain ⟨d,hd,c,hc,floor⟩ := h M
  obtain ⟨F,t⟩ := floor.gauge hc
  exact ⟨d,hd,F,c,hc,t⟩

theorem compression_of_no_separation (h : ¬ VF K ⊂ VBP K) :
    ∃ M : ℕ, ∀ d ≥ M, ∀ c : ℝ, 0 < c → ∃ n : ℕ, ∃ r : ℝ,
      Expanded c (copies (fullBlock d K) n) r ∧ r < blockRate d c (tolerance d / 2) ^ n := by
  by_contra! no
  exact h (separation_of_robust_floor no)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
