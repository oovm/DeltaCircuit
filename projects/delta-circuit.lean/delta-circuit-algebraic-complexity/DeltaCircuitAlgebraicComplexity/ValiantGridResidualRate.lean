import DeltaCircuitAlgebraicComplexity.ValiantGridRepairTradeoff

/-! A fixed positive discount forces an exponential residual rank on
the same actual summands, uniformly over all affordable partial refills. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open JointResponse
variable {d k n : ℕ} {K A : Type} [Field K] [Fintype A] {γ q : ℝ}

def repairRate (γ q : ℝ) := γ / (4 * (|Real.log q| + 1))

theorem repairRate_pos (pos : 0 < γ) (q : ℝ) : 0 < repairRate γ q := by
  unfold repairRate
  positivity

theorem repair_payment (pos : 0 < γ) (q : ℝ) (n : ℕ) :
    (⌊repairRate γ q * n⌋₊ : ℝ) * Real.log q ≤ γ*n/4 := by
  have h := Nat.floor_le (mul_nonneg (repairRate_pos pos q).le (Nat.cast_nonneg n))
  have eq : repairRate γ q * (4 * (|Real.log q| + 1)) = γ :=
    div_mul_cancel₀ _ (by positivity)
  calc
    _ ≤ (⌊repairRate γ q * n⌋₊ : ℝ) * (|Real.log q| + 1) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
        (Nat.cast_nonneg _)
    _ ≤ repairRate γ q * n * (|Real.log q| + 1) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by linarith only [congrArg (fun t : ℝ => t * n) eq]

def RankBarrier (f : Fin k → Tensor (Arena d) A K) (l : Fin k → List (Kind d K))
    (budget : ℝ) (r : ℕ) : Prop :=
  ∀ (W : Fin k → Submodule K (Tensor (Arena d) A K)),
    (∀ a, FreeSpace (assemble (l a)) (W a)) → (∀ a, f a ∈ W a) →
    ∀ i j : Fin k, i ≠ j → ∀ u : List (Kind d K), mass u ≤ budget →
    ∀ (J : Type) [Fintype J] (v : J → Tensor (Arena d) A K),
      (∀ b, Locally (assemble (u ++ l i)) (box (v b))) →
      f j - ∑ b, v b ∈ repairSpace W (Finset.univ.erase j) →
      2^r ≤ residualRank (repairSpace W (Finset.univ.erase j)) v

def HardRepairs (d : ℕ) (K : Type) [Field K] (n k : ℕ) (γ c : ℝ) : Prop :=
  let x := copies (fullBlock d K) n
  letI := x.finite
  ∃ (f : Fin k → Tensor (Arena d) x.alphabet K) (l : Fin k → List (Kind d K)),
    (∑ i, f i) = x.data ∧
    (∀ i, Locally (assemble (l i)) (box (f i)) ∧ mass (l i) ≤ (2*d-γ)*n) ∧
    Essential (Real.exp ((2*d-γ/2)*n)) f ∧ RankBarrier f l (γ*n/4) ⌊c*n⌋₊

theorem Rigid.hard_repairs (h : Rigid d K n k γ (γ/2) q)
    (pos : 0 < γ) (bit : Single 1 (allBit d K) q) :
    HardRepairs d K n k γ (repairRate γ q) := by
  let x := copies (fullBlock d K) n
  let := x.finite
  obtain ⟨f,l,sum,maps,ess,_⟩ := h
  refine ⟨f,l,sum,maps,ess,?_⟩
  intro W free base i j ne u hu J inst v loc diff
  refine ess.repair_tradeoff ne bit (fun a => (maps a).2) W free base u ?_ ?_ v loc diff
  · linarith only [hu,mul_nonneg pos.le (Nat.cast_nonneg (α := ℝ) n)]
  · linarith only [hu,repair_payment pos q n]

theorem hard_repairs_recurrence (a : ∃ j, recurring d K j) (hd : 0 < d) :
    ∃ k ≥ 2, ∃ γ : ℝ, 0 < γ ∧ ∃ q : ℝ, Single 1 (allBit d K) q ∧
      0 < repairRate γ q ∧ ∀ N : ℕ, ∃ n ≥ N, HardRepairs d K n k γ (repairRate γ q) := by
  obtain ⟨k,hk,γ,pos,q,bit,all⟩ := rigid_recurrence a hd
  refine ⟨k,hk,γ,pos,q,bit,repairRate_pos pos q,?_⟩
  intro N
  obtain ⟨n,hn,h⟩ := all (γ/2) (by positivity) (by linarith) N
  exact ⟨n,hn,h.hard_repairs pos bit⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
