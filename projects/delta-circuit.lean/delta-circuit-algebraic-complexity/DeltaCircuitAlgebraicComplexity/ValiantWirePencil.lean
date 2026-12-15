import DeltaCircuitAlgebraicComplexity.ValiantWireOptimalTest

/-! Coefficient matrices of a homogeneous group act on the original
products. Any direction that outside partners absorb must avoid a
rank drop along the entire affine line through the identity. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

def block (S : Finset I) (c : Ends E Bool) (o : Input E w) (u v : I → Table E K w) :
    Matrix (↥S) (↥S) K →ₗ[K] Table E K w where
  toFun M := ∑ i : ↥S, ∑ j : ↥S, M i j • piece c o (u i) (v j)
  map_add' M N := by simp [add_smul,sum_add_distrib]
  map_smul' x M := by simp [smul_sum,mul_smul]

omit [Fintype I] in
theorem block_one (S : Finset I) (c : Ends E Bool) (o : Input E w) (u v : I → Table E K w) :
    block S c o u v 1 = ∑ i ∈ S, piece c o (u i) (v i) := by
  rw [← sum_finset_coe]
  simp [block,Matrix.one_apply,ite_smul]

omit [Fintype I] in
theorem block_rank (S : Finset I) (c : Ends E Bool) (o : Input E w)
    (u v : I → Table E K w) (M : Matrix (↥S) (↥S) K) :
    cutRank c (block S c o u v M) ≤ M.rank := by
  let L : Matrix (Input E w) (↥S) K := Matrix.of fun x i => u i (splice c x o)
  let R : Matrix (↥S) (Input E w) K := Matrix.of fun j y => v j (splice c o y)
  have eq : Matrix.of (fun x y => block S c o u v M (splice c x y)) = L * (M * R) := by
    ext x y
    change (∑ i : ↥S, ∑ j : ↥S, M i j • piece c o (u i) (v j)) (splice c x y) = (L * (M * R)) x y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,piece,splice_left,splice_right,
      Matrix.mul_apply,of_apply,L,R,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
  unfold cutRank
  rw [eq]
  exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _)

theorem Least.gap_mem (h : Least m o a u v) (S : Finset I) (c : Ends E Bool)
    (same : ∀ i ∈ S, a i = c) (side : I → Bool) :
    agree K - block S c o u v 1 ∈ outside S o a u v side := by
  let F := fun i => piece (a i) o (u i) (v i)
  have eq : (agree K) = ∑ i, F i := by
    funext z
    rw [Finset.sum_apply]
    exact h.total z
  have sub : block S c o u v 1 = ∑ i ∈ S, F i := by
    rw [block_one]
    exact sum_congr rfl fun i hi => by simp [F,same i hi]
  rw [eq,sub,← sum_sdiff (subset_univ S),add_sub_cancel_right]
  refine ⟨fun i => if side i then u i else v i,?_⟩
  apply sum_congr rfl
  intro i _
  cases e : side i <;> simp [F,replace,e]

theorem Least.pencil (h : Least m o a u v) (S : Finset I) (c : Ends E Bool)
    (wide : m ≤ crossings c) (same : ∀ i ∈ S, a i = c) (side : I → Bool)
    {M : Matrix (↥S) (↥S) K} (absorbed : block S c o u v M ∈ outside S o a u v side)
    (t : K) : IsUnit (1 - t • M) := by
  have mem := (outside S o a u v side).add_mem (h.gap_mem S c same side)
    ((outside S o a u v side).smul_mem t absorbed)
  have residual := h.residual S side mem c wide
  have eq : agree K - (agree K - block S c o u v 1 + t • block S c o u v M) =
      block S c o u v (1 - t • M) := by
    rw [map_sub,map_smul]
    abel
  rw [eq] at residual
  have lo := residual.trans (block_rank _ _ _ _ _ _)
  exact mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr
    (le_antisymm (rank_le_card_height _) (by rw [Fintype.card_coe]; exact lo)))

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
