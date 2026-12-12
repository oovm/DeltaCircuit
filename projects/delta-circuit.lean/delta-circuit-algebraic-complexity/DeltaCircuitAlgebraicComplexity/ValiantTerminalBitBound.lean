import DeltaCircuitAlgebraicComplexity.ValiantTerminalWeights

/-! The group overhead is a consequence of the zero placement.
The common weights and their scale may depend on w: the resulting
bound on a single bit depends only on the number of internal edges. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Terminal Placement

variable {K : Type} [Field K] {d w : ℕ}

theorem bit_bound (hd : 0 < d) (hw : 0 < w) (F : TerminalWeights d K)
    {P : Cost (Site d) K} {α u : ℝ} (C : Calibration P w 0 u)
    (common : ∀ f : Table d (Fin (2^w)) K, f ≠ 0 →
      P.val (pad 0 f) = α * Real.log (F.val f)) :
    α * Real.log 2 ≤ 2 * (d : ℝ) := by
  have le := C.fanout_le
  rw [common _ (diagonal_ne K hd (0 : Fin (2^w))), F.bits, Real.log_pow] at le
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr hw)
  exact (show α * Real.log 2 * w = α * (w * Real.log 2) by ring).le.trans le

def pricing (hd : 0 < d) (hw : 0 < w) (F : TerminalWeights d K)
    (α : ℝ) (pos : 0 ≤ α) (P : (ℕ → ℕ → ℤ) → Cost (Site d) K)
    (common : ∀ z (a : Fin (2^w)) (f : Table d (Fin (2^w)) K), f ≠ 0 →
      (P z).val (pad a f) = α * Real.log (F.val f))
    (edge : ∀ e, (P 0).val (array K (along d (0 : Fin (2^w)) e)) = 2 * (w : ℝ))
    (cal : ∀ z, Calibration (P z) w z (stepSize d)) :
    Pricing K d w (2*d) where
  score := F.scores hd _
  scale := α
  nonneg := pos
  bit := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact bit_bound hd hw F (cal 0) (common 0 0)
  atSites := P
  common := common
  edge := edge
  calibrated := cal

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
