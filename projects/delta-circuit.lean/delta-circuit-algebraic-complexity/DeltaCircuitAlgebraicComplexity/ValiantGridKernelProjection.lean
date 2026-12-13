import DeltaCircuitAlgebraicComplexity.ValiantGridChargedPrefix

/-! Both projections of one support control the same flattening. A box of
allowed letters bounds them simultaneously, without factoring the kernel. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Matrix
variable {J L R A K : Type} [Field K] [Fintype A]
  [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

theorem support_projections [DecidableEq A] (e : L ⊕ R ≃ J)
    (v : (J → A) → K) (s : Finset (J → A)) (supp : ∀ a ∉ s, v a = 0) :
    (Cut.flat e v).rank ≤ min (s.image fun a => (Cut.split e A a).1).card
      (s.image fun a => (Cut.split e A a).2).card := by
  apply le_min
  · apply rank_le_card_of_support_subset
    intro x hx
    by_contra out
    apply hx
    funext y
    change v (Cut.join e x y) = 0
    apply supp
    intro mem
    exact out (Finset.mem_image.mpr ⟨_,mem,congrArg Prod.fst
      ((Cut.split e A).apply_symm_apply (x,y))⟩)
  · rw [← rank_transpose]
    apply rank_le_card_of_support_subset
    intro y hy
    by_contra out
    apply hy
    funext x
    change v (Cut.join e x y) = 0
    apply supp
    intro mem
    exact out (Finset.mem_image.mpr ⟨_,mem,congrArg Prod.snd
      ((Cut.split e A).apply_symm_apply (x,y))⟩)

theorem box_flat_rank [Fintype J] [DecidableEq J] (e : L ⊕ R ≃ J)
    (v : (J → A) → K) (w : J → Finset A) (supp : ∀ a ∉ Fintype.piFinset w, v a = 0) :
    (Cut.flat e v).rank ≤ min (∏ i : L, (w (e (.inl i))).card)
      (∏ i : R, (w (e (.inr i))).card) := by
  classical
  apply (support_projections e v _ supp).trans
  apply min_le_min
  · rw [← Fintype.card_piFinset (fun i : L => w (e (.inl i)))]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp ha (e (.inl i))
  · rw [← Fintype.card_piFinset (fun i : R => w (e (.inr i)))]
    apply Finset.card_le_card
    intro y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp ha (e (.inr i))

variable {d : ℕ} {b : Finset (Fin d)}

def boxCost (b : Finset (Fin d)) (σ : Fin d → Bool) (w : b → ℕ)
    (h : Arena d → ℝ) (u : ℝ) :=
  min (∏ i : {i : b // h (tipAt i (σ i)) < u}, w i.val)
    (∏ i : {i : b // ¬h (tipAt i (σ i)) < u}, w i.val)

theorem kernelRank_box (σ : Fin d → Bool) (v : (b → A) → K)
    (w : b → Finset A) (supp : ∀ a ∉ Fintype.piFinset w, v a = 0)
    (h : Arena d → ℝ) (u : ℝ) :
    kernelRank b σ v h u ≤ boxCost b σ (fun i => (w i).card) h u :=
  box_flat_rank (Equiv.sumCompl fun i : b => h (tipAt i (σ i)) < u) v w supp

theorem boxCost_sq (σ : Fin d → Bool) (w : b → ℕ) (h : Arena d → ℝ) (u : ℝ) :
    boxCost b σ w h u ^ 2 ≤ ∏ i, w i := by
  rw [sq, ← Fintype.prod_subtype_mul_prod_subtype (fun i : b => h (tipAt i (σ i)) < u) w]
  exact Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
