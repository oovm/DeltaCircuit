import DeltaCircuitAlgebraicComplexity.ValiantGridOperatorBarrier
import DeltaCircuit.OperatorPool

/-! All one-site images of all chosen templates may be subtracted at
once. Pay for the operator span and the surviving responses additively. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open JointResponse
variable {d k r : ℕ} {K A J T : Type} [Field K] [Fintype A] [Fintype J] [Fintype T]
  {p : ℝ} {f : Fin k → Tensor (Arena d) A K} {l : Fin k → List (Kind d K)}
  {i j : Fin k} {u : List (Kind d K)}
  {W : Fin k → Submodule K (Tensor (Arena d) A K)}

theorem RankBarrier.pool_lower {U : Type} [AddCommGroup U] [Module K U]
    (hard : RankBarrier f l p r)
    (free : ∀ a, FreeSpace (assemble (l a)) (W a)) (base : ∀ a, f a ∈ W a)
    (ne : i ≠ j) (hu : mass u ≤ p)
    (G : T → U →ₗ[K] Tensor (Arena d) A K)
    (ok : ∀ t m, Locally (assemble (u ++ l i)) (box (G t m)))
    (v : J → Tensor (Arena d) A K)
    (loc : ∀ b, Locally (assemble (u ++ l i)) (box (v b)))
    (diff : f j - ∑ b, v b ∈ JointResponse.pool (repairSpace W (Finset.univ.erase j)) G) :
    let S := repairSpace W (Finset.univ.erase j)
    2^r ≤ operatorRank S G + residualRank (JointResponse.pool S G) v := by
  let S := repairSpace W (Finset.univ.erase j)
  obtain ⟨a,m,b,c,h⟩ := collect_pool S G v (f j) diff
  let y := Sum.elim (fun t => G (a t) (m t)) (fun t => c t • v (b t))
  have yy : f j - ∑ t, y t ∈ S := by
    rw [Fintype.sum_sum_type]
    exact h
  have ll : ∀ t, Locally (assemble (u ++ l i)) (box (y t)) := by
    rintro (t | t)
    · exact ok _ _
    · exact (loc _).scale _
  have lo := hard W free base i j ne u hu _ y ll yy
  simpa only [Fintype.card_sum,Fintype.card_fin] using lo.trans (residualRank_le _ _)

def directions (z : Format (Arena d) K) (H : T → Arena d → z.alphabet → A → K)
    (a : T × Arena d) := pivot z (H a.1) a.2

theorem RankBarrier.template_lower (hard : RankBarrier f l p r)
    (free : ∀ a, FreeSpace (assemble (l a)) (W a)) (base : ∀ a, f a ∈ W a)
    (ne : i ≠ j) (hu : mass u ≤ p)
    (H : T → Arena d → (assemble (u ++ l i)).alphabet → A → K)
    (v : J → Tensor (Arena d) A K)
    (loc : ∀ b, Locally (assemble (u ++ l i)) (box (v b)))
    (diff : f j - ∑ b, v b ∈ repairSpace W (Finset.univ.erase j)) :
    2^r ≤ Fintype.card T * Fintype.card (Arena d) +
      residualRank (JointResponse.pool (repairSpace W (Finset.univ.erase j))
        (directions (assemble (u ++ l i)) H)) v := by
  let z := assemble (u ++ l i)
  let := z.finite
  let S := repairSpace W (Finset.univ.erase j)
  have h := hard.pool_lower free base ne hu (directions z H)
    (fun t M => ⟨Function.update (H t.1) t.2 M,rfl⟩) v loc
    ((show S ≤ JointResponse.pool S (directions z H) from le_sup_left) diff)
  have size := operatorRank_le S (directions z H)
  rw [Fintype.card_prod] at size
  exact h.trans (Nat.add_le_add_right size _)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
