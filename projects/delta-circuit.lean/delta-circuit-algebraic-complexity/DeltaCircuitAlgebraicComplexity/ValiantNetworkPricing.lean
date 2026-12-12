import DeltaCircuitAlgebraicComplexity.ValiantNetworkSupply

/-! Internal placements may vary, but all placements must agree on
the same terminal tensors. No condition mentions a decoder or a sum
of competing trees. Construction of such prices remains open here. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Mixed Terminal Placement

structure Pricing (K : Type) [Field K] (d w B : ℕ) where
  score : Scores d (Fin (2^w)) K
  scale : ℝ
  nonneg : 0 ≤ scale
  bit : scale * Real.log 2 ≤ B
  atSites : (ℕ → ℕ → ℤ) → Cost (Site d) K
  common : ∀ z (a : Fin (2^w)) (f : Table d (Fin (2^w)) K), f ≠ 0 →
    (atSites z).val (pad a f) = score.price scale f
  edge : ∀ e, (atSites 0).val (array K (along d (0 : Fin (2^w)) e)) = 2 * (w : ℝ)
  calibrated : ∀ z, Calibration (atSites z) w z (stepSize d)

variable {K : Type} [Field K] {d w B : ℕ}

def Pricing.certificate (P : Pricing K d w B) : Certificate K d w B where
  score := P.score
  scale := P.scale
  nonneg := P.nonneg
  bit := P.bit
  target_le := by
    have nz := equality_ne_zero d K (0 : Fin (2^w))
    rw [← P.common 0 0 _ nz, (P.atSites 0).target_bits 0 P.edge]
  local_le := by
    intro a b g n ord nz
    rw [← P.common (site g.tree n) a _ nz]
    exact decoder_le _ a b g n ord (P.calibrated _)

theorem separation_of_pricing (prices : ∀ d : ℕ, 0 < d → ∃ B : ℕ,
    ∀ w : ℕ, 0 < w → Nonempty (Pricing K d w B)) :
    VF K ⊂ VBP K := by
  apply separation_of_certified
  intro d hd
  obtain ⟨B, all⟩ := prices d hd
  exact ⟨B, fun w hw => (all w hw).map Pricing.certificate⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
