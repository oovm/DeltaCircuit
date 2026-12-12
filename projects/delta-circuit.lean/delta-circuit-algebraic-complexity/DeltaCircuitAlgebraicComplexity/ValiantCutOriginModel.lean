import DeltaCircuitAlgebraicComplexity.ValiantCutBalance

/-! One explicit terminal partition separates every opposite pair.
Its two internal extensions give a simultaneous origin model for all
widths. This does not assert calibration at displaced slots. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut
open Terminal

def opposite (d : ℕ) : Fin d ⊕ Fin d ≃ Port d where
  toFun := Sum.elim (fun k => (k,false)) (fun k => (k,true))
  invFun p := if p.2 then .inr p.1 else .inl p.1
  left_inv := by rintro (k | k) <;> rfl
  right_inv := by rintro ⟨k,b⟩; cases b <;> rfl

theorem opposite_edge {d w : ℕ} (K : Type) [Field K] (a : Fin (2^w)) (k : Fin d) :
    (balanced (opposite d) K).val (array K (along d a k)) = 2 * (w : ℝ) :=
  pair_exact (opposite d) K a (k,false) (k,true) (by exact Bool.false_ne_true)

theorem opposite_target (K : Type) [Field K] (d w : ℕ) :
    (balanced (opposite d) K).val (pad 0 (equality d (Fin (2^w)) K)) =
      2 * (d : ℝ) * w :=
  Cost.target_bits _ _ (opposite_edge K _)

theorem origin_model (K : Type) [Field K] {d : ℕ} (hd : 0 < d) :
    ∃ (F : TerminalWeights d K) (P : Cost (Site d) K),
      (∀ (A : Type) [Fintype A] (a : A) (f : Table d A K),
        P.val (pad a f) = (2 * perBit) * Real.log (F.val f)) ∧
      (∀ (w : ℕ) (a : Fin (2^w)) (k : Fin d),
        P.val (array K (along d a k)) = 2 * (w : ℝ)) ∧
      ∀ (w : ℕ) (u : ℝ), Calibration P w 0 u := by
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  exact ⟨weights (opposite d) K, balanced (opposite d) K,
    fun _ _ a f => both_common (opposite d) a f _ perBit_nonneg,
    fun _ a k => opposite_edge K a k, balanced_origin (opposite d) K⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut
