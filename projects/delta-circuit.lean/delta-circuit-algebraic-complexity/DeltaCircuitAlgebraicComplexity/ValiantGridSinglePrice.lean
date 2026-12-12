import DeltaCircuitAlgebraicComplexity.ValiantGridProjectedShare

/-! A single locally decoded stock pays exactly the demand threshold.
This holds for every product of demands, before completing the block. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k : ℕ} {K A : Type} [Field K] [Fintype A]
  {c p r B : ℝ} {z : Format (Arena d) K} {f : Tensor (Arena d) A K}

theorem Supply.mean (s : Supply d K c z p) (hc : 0 < c) :
    MeanScan z (c * Real.log p) := by
  cases s with
  | target e =>
    rw [Real.log_exp,mul_div_cancel₀ _ hc.ne']
    exact mean_demand K e
  | diagonal g t fits =>
    rw [Real.log_exp,mul_div_cancel₀ _ hc.ne']
    exact mean_share K g t fits
  | link g a =>
    rw [Real.log_exp,mul_div_cancel₀ _ hc.ne']
    exact mean_link K g a

theorem Stock.mean (s : Stock d K c z p) (hc : 0 < c) :
    MeanScan z (c * Real.log p) := by
  induction s with
  | empty => rw [Real.log_one,mul_zero]; exact mean_unit d K
  | push t a ih =>
    rw [Real.log_mul a.pos.ne' t.pos.ne',add_comm,mul_add]
    exact ih.pair (a.mean hc)

theorem Targets.mean (t : Targets d K c z p) (hc : 0 < c) :
    MeanScan z (c * Real.log p) := by
  induction t with
  | empty => rw [Real.log_one,mul_zero]; exact mean_unit d K
  | single e => exact (Supply.target e).mean hc
  | pair a b i j =>
    rw [Real.log_mul a.pos.ne' b.pos.ne',mul_add]
    exact i.pair j

theorem Targets.single_le (t : Targets d K c z p) (hc : 0 < c) (h : Single c z r) :
    p ≤ r := by
  have pos := h.pos
  obtain ⟨_,stock,m⟩ := h
  exact (Real.log_le_log_iff t.pos pos).mp (le_of_mul_le_mul_left
    ((stock.mean hc).le (t.mean hc) m) hc)

theorem Capped.zero_or_single (a : Capped d K c A B f k) :
    (k = 0 → f = 0) ∧ (k = 1 → ∃ r, Single c (box f) r ∧ r ≤ B) := by
  induction a with
  | zero => exact ⟨fun _ => rfl,by simp⟩
  | term s le => exact ⟨by simp,fun _ => ⟨_,s,le⟩⟩
  | @plus u v i j _ _ l r =>
    constructor
    · intro h
      rw [l.1 (by omega),r.1 (by omega),zero_add]
    · intro h
      rcases Nat.eq_zero_or_pos i with e | e
      · rw [l.1 e,zero_add]
        exact r.2 (by omega)
      · rw [r.1 (by omega),add_zero]
        exact l.2 (by omega)

theorem Targets.one_iff (t : Targets d K c z p) (hc : 0 < c) :
    UnderCap c z B 1 ↔ p ≤ B := by
  let := z.finite
  refine ⟨fun h => ?_,t.stop⟩
  obtain ⟨_,s,le⟩ := (Capped.zero_or_single (A := z.alphabet) h).2 rfl
  exact (t.single_le hc s).trans le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
