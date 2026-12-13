import DeltaCircuitAlgebraicComplexity.ValiantGridKernelAction

/-! The eliminating relation may be sought on any chosen set of addresses
larger than the deficient rank. All subsequent cuts see that same support. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Matrix
variable {K X Y A : Type} [Field K] [Fintype X] [Fintype Y] [Fintype A]
  {d : ℕ} {b : Finset (Fin d)}

theorem supported_kernel (M : Matrix X Y K) (s : Finset X) (lt : M.rank < s.card) :
    ∃ (v : X → K) (x : X), v x = 1 ∧ (∀ a ∉ s, v a = 0) ∧ ∀ y, ∑ a, v a * M a y = 0 := by
  classical
  have low : (M.submatrix (fun i : s => i.val) id).rank < Fintype.card s := by
    rw [Fintype.card_coe]
    exact (rank_submatrix_le _ _ _).trans_lt lt
  obtain ⟨u,x,norm,kill⟩ := slice_kernel _ low
  let v (a : X) := if ha : a ∈ s then u ⟨a,ha⟩ else 0
  refine ⟨v,x.val,by simp [v,x.property,norm],fun a ha => by simp [v,ha],?_⟩
  intro y
  have eq : (∑ a, v a * M a y) = ∑ a ∈ s, v a * M a y := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => by simp [v,ha])
  rw [eq,← Finset.sum_attach]
  rw [Finset.attach_eq_univ]
  refine Eq.trans (Finset.sum_congr rfl ?_) (kill y)
  intro a _
  change v a.val * M a.val y = u a * M a.val y
  rw [show v a.val = u a by exact dite_eq_left a.property]

theorem supported_block {σ : Fin d → Bool} {f : Tensor (Arena d) A K}
    (s : Finset (b → A)) (lt : (blockMatrix b σ f).rank < s.card) :
    ∃ (v : (b → A) → K) (x : b → A), v x = 1 ∧ (∀ a ∉ s, v a = 0) ∧
      contractBlock b σ v x f = 0 := by
  obtain ⟨v,x,one,supp,zero⟩ := supported_kernel _ s lt
  exact ⟨v,x,one,supp,funext fun y => zero (x,y)⟩

theorem support_row_bound {J L R : Type} [Fintype J] [Fintype L] [Fintype R]
    [DecidableEq J] [DecidableEq L] [DecidableEq R] (e : L ⊕ R ≃ J)
    (v : (J → A) → K) (s : Finset (J → A)) (supp : ∀ a ∉ s, v a = 0) :
    (Cut.flat e v).rank ≤ s.card := by
  classical
  let p (x : J → A) := (Cut.split e A x).1
  apply le_trans _ (Finset.card_image_le (f := p) (s := s))
  apply rank_le_card_of_support_subset
  intro x hx
  by_contra out
  apply hx
  funext y
  change v (Cut.join e x y) = 0
  apply supp
  intro mem
  apply out
  refine Finset.mem_image.mpr ⟨_,mem,?_⟩
  exact congrArg Prod.fst ((Cut.split e A).apply_symm_apply (x,y))

theorem kernelRank_support (σ : Fin d → Bool) (v : (b → A) → K)
    (s : Finset (b → A)) (supp : ∀ a ∉ s, v a = 0) (h : Arena d → ℝ) (u : ℝ) :
    kernelRank b σ v h u ≤ s.card :=
  support_row_bound (Equiv.sumCompl fun i : b => h (tipAt i (σ i)) < u) v s supp

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
