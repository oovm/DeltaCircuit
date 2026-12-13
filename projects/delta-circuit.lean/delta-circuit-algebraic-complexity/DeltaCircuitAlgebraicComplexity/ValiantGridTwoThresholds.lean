import DeltaCircuitAlgebraicComplexity.ValiantGridTwoShares

/-! One missing bit on a thin cut leaves at most one bit of loss
for the partner. Two missing bits force the full price with no slack. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d N : ℕ} {K : Type} [Field K] {y z w : Format (Arena d) K}
  {c p q B : ℝ} {h : Arena d → ℝ} {t : ℝ}

theorem Targets.thin_partner (a : Targets d K c y p) (b : TwoFrom y z w)
    (bin : BinaryRanks z) (thin : Thin h t)
    (drop : levelRank h t z < levelRank h t y) :
    ∀ g u, levelRank g u y ≤ 2 * levelRank g u w := by
  intro g u
  by_contra! low
  obtain ⟨i,j,ne,r,s,_,hi,_,hj⟩ := a.strict_crossing b.swap bin low drop
  exact ne (thin i j r (!s) hi hj)

theorem Targets.thin_full (a : Targets d K c y p) (b : TwoFrom y z w)
    (bin : BinaryRanks w) (thin : Thin h t)
    (drop : 2 * levelRank h t z < levelRank h t y) :
    ∀ g u, levelRank g u y ≤ levelRank g u w := by
  intro g u
  obtain ⟨σ,al⟩ := some_alignment g u
  exact a.full_partner b bin (thin_aligned thin σ) (Or.inl al) drop

theorem thin_bit_length (hc : 0 < c) (b : TwoFrom (copies (fullBlock d K) N) z w)
    (s : Stock d K c z p) (r : Stock d K c w q)
    (thin : Thin h t) (drop : levelRank h t z < levelRank h t (copies (fullBlock d K) N)) :
    2 * (d:ℝ) * N ≤ c * Real.log q + 2 * d := by
  have le := ((full_targets d K c).copies N).thin_partner b s.binary thin drop
  have cov : Covered d K c N q (2^1) := ⟨w,q,r,le_rfl,fun x u => le _ u⟩
  simpa using cov.binary_length hc

theorem thin_deep_length (hc : 0 < c) (b : TwoFrom (copies (fullBlock d K) N) z w)
    (r : Stock d K c w q) (thin : Thin h t)
    (drop : 2 * levelRank h t z < levelRank h t (copies (fullBlock d K) N)) :
    2 * (d:ℝ) * N ≤ c * Real.log q := by
  have le := ((full_targets d K c).copies N).thin_full b r.binary thin drop
  have cov : Covered d K c N q (2^0) := by
    refine ⟨w,q,r,le_rfl,?_⟩
    intro x u
    rw [pow_zero,one_mul]
    exact le _ u
  simpa using cov.binary_length hc

theorem cheap_two_full_thin (hc : 0 < c)
    (b : UnderCap c (copies (fullBlock d K) N) B 2)
    (cheap : c * Real.log B + 2 * d < 2 * (d:ℝ) * N) :
    let y := copies (fullBlock d K) N
    ∃ z w p q, Stock d K c z p ∧ p ≤ B ∧ Stock d K c w q ∧ q ≤ B ∧
      TwoFrom y z w ∧ PassesThin z y 1 ∧ PassesThin w y 1 := by
  obtain ⟨u,v,x,r,s,sb,l,lb,two⟩ := ((full_targets d K c).copies N).two_sources b
  refine ⟨u,v,x,r,s,sb,l,lb,two,?_,?_⟩
  · intro g a thin
    rw [one_mul]
    by_contra! low
    exact cheap.not_ge ((thin_bit_length hc two s l thin low).trans
      (add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log l.pos lb) hc.le) le_rfl))
  · intro g a thin
    rw [one_mul]
    by_contra! low
    exact cheap.not_ge ((thin_bit_length hc two.swap l s thin low).trans
      (add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log s.pos sb) hc.le) le_rfl))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
