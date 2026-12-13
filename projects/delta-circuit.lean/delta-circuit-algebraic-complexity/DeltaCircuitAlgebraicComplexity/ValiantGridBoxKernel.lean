import DeltaCircuitAlgebraicComplexity.ValiantGridThinBox

/-! Choose the support inside a prescribed box after taking the actual
rank of the failed sum. The same normalized relation works for all cuts. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {b : Finset (Fin d)} {σ : Fin d → Bool}
  {A K : Type} [Fintype A] [Field K] {v : (b → A) → K} {m : ℕ} {u : b → ℕ}

def BoxWitness (b : Finset (Fin d)) (σ : Fin d → Bool) (v : (b → A) → K)
    (m : ℕ) (u : b → ℕ) : Prop :=
  ∃ w : b → ℕ, (∀ i, w i ≤ u i) ∧ m < (∏ i, w i) ∧ (∏ i, w i) ≤ max 1 (2*m) ∧
    ((∃ j, m < u j) → ∃ j, ∀ i, i ≠ j → w i ≤ 1) ∧
    ∀ h r, kernelRank b σ v h r ≤ boxCost b σ w h r

theorem BoxWitness.square (src : BoxWitness b σ v m u) (h : Arena d → ℝ) (r : ℝ) :
    kernelRank b σ v h r ^ 2 ≤ max 1 (2*m) := by
  obtain ⟨w,_,_,vol,_,cap⟩ := src
  exact (Nat.pow_le_pow_left (cap h r) 2).trans ((boxCost_sq σ w h r).trans vol)

theorem BoxWitness.free (src : BoxWitness b σ v m u) (small : ∃ j, m < u j)
    (h : Arena d → ℝ) (r : ℝ) : kernelRank b σ v h r ≤ 1 := by
  obtain ⟨w,_,_,_,pin,cap⟩ := src
  obtain ⟨j,hj⟩ := pin small
  exact (cap h r).trans (boxCost_pinned σ w j hj h r)

theorem boxed_eliminator {f : Tensor (Arena d) A K}
    (cap : ∀ i, u i ≤ Fintype.card A) (room : (blockMatrix b σ f).rank < ∏ i, u i) :
    ∃ (v : (b → A) → K) (x : b → A), v x = 1 ∧ contractBlock b σ v x f = 0 ∧
      (∀ h r, kernelRank b σ v h r ≤ (blockMatrix b σ f).rank + 1) ∧
      BoxWitness b σ v (blockMatrix b σ f).rank u := by
  classical
  obtain ⟨w,le,lt,vol,pin⟩ := fit_box u _ room
  have exists_sets (i : b) : ∃ s : Finset A, s.card = w i := by
    have lim := (le i).trans (cap i)
    rw [← Finset.card_univ] at lim
    obtain ⟨s,_,size⟩ := Finset.exists_subset_card_eq lim
    exact ⟨s,size⟩
  choose W size using exists_sets
  have enough : (blockMatrix b σ f).rank + 1 ≤ (Fintype.piFinset W).card := by
    rw [Fintype.card_piFinset]
    simpa only [size] using Nat.succ_le_of_lt lt
  obtain ⟨t,sub,count⟩ := Finset.exists_subset_card_eq enough
  obtain ⟨v,x,one,supp,zero⟩ := supported_block (σ := σ) (f := f) t
    (by rw [count]; exact Nat.lt_succ_self _)
  refine ⟨v,x,one,zero,fun h r => (kernelRank_support σ v t supp h r).trans_eq count,
    w,le,lt,vol,pin,?_⟩
  intro h r
  have inside : ∀ a ∉ Fintype.piFinset W, v a = 0 := fun a ha => supp a (mt (@sub a) ha)
  simpa only [size] using kernelRank_box σ v W inside h r

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
