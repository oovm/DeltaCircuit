import DeltaCircuitAlgebraicComplexity.ValiantGridResidualRate
import DeltaCircuit.OperatorSamples

/-! A pivot may depend on the label. Combine its decoder matrices before
counting the remaining operators, always modulo the same joint repair space. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open JointResponse
variable {d k r : ℕ} {K A J U : Type} [Field K] [Fintype A] [Fintype J]
  [AddCommGroup U] [Module K U] {p : ℝ}
  {f : Fin k → Tensor (Arena d) A K} {l : Fin k → List (Kind d K)}
  {i j : Fin k} {u : List (Kind d K)}
  {W : Fin k → Submodule K (Tensor (Arena d) A K)}

theorem RankBarrier.operator_lower (hard : RankBarrier f l p r)
    (free : ∀ a, FreeSpace (assemble (l a)) (W a)) (base : ∀ a, f a ∈ W a)
    (ne : i ≠ j) (hu : mass u ≤ p)
    (F : J → U →ₗ[K] Tensor (Arena d) A K)
    (loc : ∀ b m, Locally (assemble (u ++ l i)) (box (F b m))) (v : J → U)
    (diff : f j - ∑ b, F b (v b) ∈ repairSpace W (Finset.univ.erase j)) :
    2^r ≤ operatorRank (repairSpace W (Finset.univ.erase j)) F := by
  let S := repairSpace W (Finset.univ.erase j)
  obtain ⟨a,_,reduce⟩ := collect_operators S F
  obtain ⟨m,hm⟩ := reduce v
  have h := S.add_mem diff hm
  rw [sub_add_sub_cancel] at h
  have lo := hard W free base i j ne u hu _ (fun t => F (a t) (m t))
    (fun t => loc _ _) h
  simpa only [Fintype.card_fin] using lo.trans (residualRank_le _ _)

def pivot (z : Format (Arena d) K) (L : Arena d → z.alphabet → A → K)
    (s : Arena d) : (z.alphabet → A → K) →ₗ[K] Tensor (Arena d) A K :=
  let := z.finite
  varyMap z.data L s

omit [Fintype A] in
theorem pivot_base (z : Format (Arena d) K) (L : Arena d → z.alphabet → A → K)
    (s : Arena d) :
    let := z.finite
    pivot z L s (L s) = action z.data L := by
  let := z.finite
  change action z.data (Function.update L s (L s)) = _
  rw [Function.update_eq_self]

theorem RankBarrier.pivot_lower (hard : RankBarrier f l p r)
    (free : ∀ a, FreeSpace (assemble (l a)) (W a)) (base : ∀ a, f a ∈ W a)
    (ne : i ≠ j) (hu : mass u ≤ p)
    (L : J → Arena d → (assemble (u ++ l i)).alphabet → A → K)
    (diff : let z := assemble (u ++ l i)
            let := z.finite
            f j - ∑ b, action z.data (L b) ∈ repairSpace W (Finset.univ.erase j))
    (s : J → Arena d) :
    2^r ≤ operatorRank (repairSpace W (Finset.univ.erase j))
      (fun b => pivot (assemble (u ++ l i)) (L b) (s b)) := by
  let z := assemble (u ++ l i)
  let := z.finite
  refine hard.operator_lower free base ne hu _
    (fun b M => ⟨Function.update (L b) (s b) M,rfl⟩) (fun b => L b (s b)) ?_
  simpa only [pivot_base] using diff

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
