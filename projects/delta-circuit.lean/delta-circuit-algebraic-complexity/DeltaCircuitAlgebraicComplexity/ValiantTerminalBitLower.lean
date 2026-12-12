import DeltaCircuitAlgebraicComplexity.ValiantTerminalBitBound

/-! A shared terminal label supplies any one of the opposite pairs.
Consequently the bit scale is positive and bounded away from zero. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Terminal

variable {K Q : Type} [Field K] [Fintype Q] {d w : ℕ}

def commonWord (d : ℕ) (a r : Q) : Site d → Q := Sum.elim (fun _ => a) (fun _ => r)

theorem pad_diagonal (K : Type) [Field K] (d : ℕ) (a : Q) :
    pad a (diagonal K d Q) = series K (commonWord d a) := by
  classical
  funext y
  have eq (r : Q) : commonWord d a r = y ↔
      (∀ i, y (.inl i) = a) ∧ (fun _ : Port d => r) = fun p => y (.inr p) := by
    constructor
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
    · rintro ⟨h, e⟩
      funext i
      cases i with
      | inl i => exact (h i).symm
      | inr p => exact congrFun e p
  unfold pad diagonal series
  by_cases h : ∀ i, y (.inl i) = a
  · rw [ite_eq_left h]
    exact Finset.sum_congr rfl fun r _ => by simp [eq r, h]
  · rw [ite_eq_right h]
    exact (Finset.sum_eq_zero fun r _ => by simp [eq r, h]).symm

theorem wire_of_diagonal (K : Type) [Field K] (a : Q) (e : Fin d) :
    Restricts (pad a (diagonal K d Q)) (array K (along d a e)) := by
  rw [pad_diagonal]
  refine relabel K (commonWord d a) (along d a e) (fun i z => along d a e z i) ?_
  intro r i
  cases i <;> simp [along, wire, share, commonWord]

theorem bit_lower (hd : 0 < d) (hw : 0 < w) (F : TerminalWeights d K)
    {P : Cost (Site d) K} {α : ℝ}
    (common : ∀ f : Table d (Fin (2^w)) K, f ≠ 0 →
      P.val (pad 0 f) = α * Real.log (F.val f))
    (edge : ∀ e, P.val (array K (along d (0 : Fin (2^w)) e)) = 2 * (w : ℝ)) :
    2 ≤ α * Real.log 2 := by
  have le := P.mono (wire_of_diagonal K (0 : Fin (2^w)) (⟨0,hd⟩ : Fin d))
  rw [edge, common _ (diagonal_ne K hd (0 : Fin (2^w))), F.bits, Real.log_pow] at le
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr hw)
  exact le.trans_eq (by ring)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
