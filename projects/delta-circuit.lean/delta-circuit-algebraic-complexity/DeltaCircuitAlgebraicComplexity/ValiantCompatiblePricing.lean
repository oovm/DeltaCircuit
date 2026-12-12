import DeltaCircuitAlgebraicComplexity.ValiantTerminalBitLower

/-! It suffices to produce compatible site costs one width at a time.
Neither positivity of the scale nor a width-uniform bound is an input. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Terminal Placement

variable {K : Type} [Field K] {d w : ℕ}

structure Compatible (K : Type) [Field K] (d w : ℕ) where
  weights : TerminalWeights d K
  scale : ℝ
  cost : (ℕ → ℕ → ℤ) → Cost (Site d) K
  common : ∀ z (a : Fin (2^w)) (f : Table d (Fin (2^w)) K), f ≠ 0 →
    (cost z).val (pad a f) = scale * Real.log (weights.val f)
  edge : ∀ e, (cost 0).val (array K (along d (0 : Fin (2^w)) e)) = 2 * (w : ℝ)
  calibrated : ∀ z, Calibration (cost z) w z (stepSize d)

namespace Compatible
variable (C : Compatible K d w)

theorem interval (hd : 0 < d) (hw : 0 < w) :
    2 ≤ C.scale * Real.log 2 ∧ C.scale * Real.log 2 ≤ 2 * (d : ℝ) :=
  ⟨bit_lower hd hw C.weights (C.common 0 0) C.edge,
    bit_bound hd hw C.weights (C.calibrated 0) (C.common 0 0)⟩

theorem positive (hd : 0 < d) (hw : 0 < w) : 0 < C.scale := by
  by_contra! bad
  have h := mul_nonpos_of_nonpos_of_nonneg bad (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  linarith [(C.interval hd hw).1]

def toPricing (hd : 0 < d) (hw : 0 < w) : Pricing K d w (2*d) :=
  pricing hd hw C.weights C.scale (C.positive hd hw).le C.cost C.common C.edge C.calibrated

end Compatible

theorem separation_of_compatible (h : ∀ d w : ℕ, 0 < d → 0 < w →
    Nonempty (Compatible K d w)) : VF K ⊂ VBP K := by
  apply separation_of_pricing
  intro d hd
  exact ⟨2*d, fun w hw => (h d w hd hw).map fun C => C.toPricing hd hw⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
