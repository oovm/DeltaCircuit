import DeltaCircuitAlgebraicComplexity.ValiantGridSparseKernel

/-! Choose the eliminating relation after observing the failed sum. Its
support and every later flattening rank are at most one plus that sum's rank. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Matrix
variable {d : ℕ} {A K I : Type} [Field K] [Fintype A] [Nonempty A]
  {s b : Finset (Fin d)} {t : Finset I} {z : I → Format (Arena d) K}
  {P : (Arena d → ℝ) → ℝ → ℕ}

def RankSum (A : Type) [Fintype A] (z : I → Format (Arena d) K)
    (s : Finset (Fin d)) (t : Finset I) (P : (Arena d → ℝ) → ℝ → ℕ) : Prop :=
  ∃ f : I → Tensor (Arena d) A K, (∑ a ∈ t, f a) = wordTarget K A s ∧
    ∀ a ∈ t, ∀ h u, LiveBound s h u (f a) (P h u * levelRank h u (z a))

theorem WordSum.initial_rank (src : WordSum A z s t) : RankSum A z s t (fun _ _ => 1) := by
  obtain ⟨f,sum,cap⟩ := src.joint
  exact ⟨f,sum,fun a ha h u => by simpa only [one_mul] using cap a ha h u trivial⟩

def RankBudget (b : Finset (Fin d)) (σ : Fin d → Bool) (v : (b → A) → K) (m : ℕ) : Prop :=
  (∃ x, v x = 1) ∧ ∀ h u,
    kernelRank b σ v h u ≤ min (m+1) ((Fintype.card A)^(splitLoss b σ h u))

omit [Nonempty A] in
theorem sparse_eliminator {σ : Fin d → Bool} {f : Tensor (Arena d) A K}
    (small : (blockMatrix b σ f).rank < (Fintype.card A)^b.card) :
    ∃ (v : (b → A) → K) (x : b → A), v x = 1 ∧ contractBlock b σ v x f = 0 ∧
      RankBudget b σ v (blockMatrix b σ f).rank := by
  classical
  have room : (blockMatrix b σ f).rank + 1 ≤ (Finset.univ : Finset (b → A)).card := by
    rw [Finset.card_univ,Fintype.card_fun,Fintype.card_coe]
    exact small
  obtain ⟨w,_,size⟩ := Finset.exists_subset_card_eq room
  obtain ⟨v,x,norm,supp,kill⟩ := supported_block (σ := σ) (f := f) w
    (by rw [size]; exact Nat.lt_succ_self _)
  exact ⟨v,x,norm,kill,⟨x,norm⟩,fun h u =>
    le_min ((kernelRank_support σ v w supp h u).trans_eq size) (kernelRank_le σ v h u)⟩

theorem RankSum.cancel [DecidableEq I] (src : RankSum A z s t P) (sub : b ⊆ s)
    (σ : Fin d → Bool) (g : Finset I) (inc : g ⊆ t)
    (h : I → Arena d → ℝ) (u : I → ℝ) (ok : ∀ a ∈ g, isolatesBlock s b σ (h a) (u a))
    (low : (∑ a ∈ g, P (h a) (u a) * levelRank (h a) (u a) (z a)) < (Fintype.card A)^b.card) :
    ∃ (v : (b → A) → K) (m : ℕ),
      m ≤ ∑ a ∈ g, P (h a) (u a) * levelRank (h a) (u a) (z a) ∧
      RankBudget b σ v m ∧
      RankSum A z (s \ b) (t \ g) (fun H r => kernelRank b σ v H r * P H r) := by
  obtain ⟨f,sum,cap⟩ := src
  have le := (joint_total b σ f g).trans (Finset.sum_le_sum fun a ha =>
    (cap a (inc ha) _ _).block (ok a ha))
  obtain ⟨v,x,one,zero,budget⟩ := sparse_eliminator (le.trans_lt low)
  refine ⟨v,_,le,budget,fun a => contractBlock b σ v x (f a),?_,?_⟩
  · rw [← contract_target sub σ v x one,← sum,contract_sum,← Finset.sum_sdiff inc]
    rw [contract_sum] at zero
    rw [zero,add_zero]
  · intro a ha H r
    rw [mul_assoc]
    exact (cap a (Finset.mem_sdiff.mp ha).1 H r).kernel v x σ

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
