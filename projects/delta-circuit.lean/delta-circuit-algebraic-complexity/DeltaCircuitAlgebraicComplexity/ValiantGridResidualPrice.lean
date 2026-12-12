import DeltaCircuitAlgebraicComplexity.ValiantGridResidualShare

/-! An affordable stock covering the residual fraction bounds the
entire target length. The converse applies after deleting any indexed term. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d N n k : ℕ} {K I : Type} [Field K] [Fintype I] [DecidableEq I]
  {c B p : ℝ} {u : I → Format (Arena d) K}

theorem Covered.binary_length (h : Covered d K c N B (2^n)) (hc : 0 < c) :
    2 * (d:ℝ) * N ≤ c * Real.log B + 2 * d * n := by
  have le := h.length hc (by positivity)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,binaryScale] at le
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact le.trans_eq (by field_simp)

theorem residual_length (hc : 0 < c)
    (f : FromFamily (copies (fullBlock d K) N) u)
    (i : I) (s : Stock d K c (u i) p) (m : I → ℕ)
    (loss : ∀ j, j ≠ i → ThinLoss (u j) (copies (fullBlock d K) N) (m j))
    (small : restMass m i < 1 - bitFraction (n+1)) :
    2 * (d:ℝ) * N ≤ c * Real.log p + 2 * d * n := by
  have a := (full_targets d K c).copies N
  have cover := a.residual_cover f i m loss s.binary n small
  have b : Covered d K c N p (2^n) := ⟨u i,p,s,le_rfl,fun x t => cover _ t⟩
  exact b.binary_length hc

theorem residual_price (hc : 0 < c) (scale : d * binaryScale ≤ c)
    (f : FromFamily (copies (fullBlock d K) N) u)
    (i : I) (s : Stock d K c (u i) p) (m : I → ℕ)
    (loss : ∀ j, j ≠ i → ThinLoss (u j) (copies (fullBlock d K) N) (m j))
    (small : restMass m i < 1 - bitFraction (n+1)) (nk : 2^n ≤ k) :
    (Real.exp (2/c)^d)^N ≤ k*p := by
  have a := (full_targets d K c).copies N
  have cover := a.residual_cover f i m loss s.binary n small
  have b : Covered d K c N p k :=
    ⟨u i,p,s,le_rfl,fun x t => (cover _ t).trans (Nat.mul_le_mul_right _ nk)⟩
  exact b.price hc (lt_of_lt_of_le (by positivity) nk) s.pos scale

theorem cheap_deletion (hc : 0 < c)
    (h : UnderCap c (copies (fullBlock d K) N) B k)
    (cheap : c * Real.log B + 2 * d * n < 2 * (d:ℝ) * N) :
    let y := copies (fullBlock d K) N
    ∃ z : Fin k → Format (Arena d) K, FromFamily y z ∧
      (∀ i, ∃ r, Stock d K c (z i) r ∧ r ≤ B) ∧
      ∀ (i : Fin k) (m : Fin k → ℕ), (∀ j, j ≠ i → ThinLoss (z j) y (m j)) →
        1 - bitFraction (n+1) ≤ restMass m i := by
  obtain ⟨z,f,s⟩ := indexed_sources h
  refine ⟨z,f,s,?_⟩
  intro i m loss
  obtain ⟨r,stock,le⟩ := s i
  by_contra! small
  exact cheap.not_ge ((residual_length hc f i stock m loss small).trans
    (add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log stock.pos le) hc.le) le_rfl))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
