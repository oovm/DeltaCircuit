import DeltaCircuitAlgebraicComplexity.ValiantSeparated

/-! Order the rows by a possibly non-injective score. A score is exceptional
if some row cannot be eliminated by strictly earlier rows. One representative
per exceptional score is already independent. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset
open scoped Classical

variable {X Y K : Type} [Field K] {r : ℕ}

def Earlier (s : X → ℤ) (f : X → Y → K) (x : X) :=
  Submodule.span K (f '' {u | s u < s x})

theorem pivot_bound {I : Type} [Fintype I] {s : X → ℤ}
    {f : X → Y → K} (h : Separated f r) (x : I → X)
    (distinct : Function.Injective (fun i => s (x i)))
    (newRow : ∀ i, f (x i) ∉ Earlier s f (x i)) : Fintype.card I ≤ r := by
  obtain ⟨A,inst,u,v,size,eq⟩ := h
  let U : I → A → K := fun i a => u a (x i)
  have li : LinearIndependent K U := by
    rw [Fintype.linearIndependent_iff]
    intro g zero i
    by_contra nz
    let T := univ.filter fun j => g j ≠ 0
    obtain ⟨j,hj,top⟩ := exists_max_image T (fun k => s (x k))
      ⟨i,mem_filter.mpr ⟨mem_univ _,nz⟩⟩
    have sum : ∑ k ∈ T, g k • f (x k) = 0 := by
      rw [sum_subset (subset_univ T) (fun k hk miss => by
        have z : g k = 0 := by by_contra ne; exact miss (mem_filter.mpr ⟨hk,ne⟩)
        rw [z,zero_smul])]
      funext y
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply,smul_eq_mul,eq,Finset.mul_sum,Pi.zero_apply]
      rw [sum_comm]
      apply sum_eq_zero
      intro a _
      have val := congrFun zero a
      rw [Finset.sum_apply] at val
      simp only [Pi.smul_apply,smul_eq_mul,U,Pi.zero_apply] at val
      simp_rw [← mul_assoc]
      rw [← sum_mul,val,zero_mul]
    rw [← sum_erase_add _ _ hj] at sum
    apply newRow j
    rw [← (Earlier s f (x j)).smul_mem_iff (mem_filter.mp hj).2,
      eq_neg_of_add_eq_zero_right sum]
    apply Submodule.neg_mem
    apply Submodule.sum_mem
    intro k hk
    obtain ⟨ne,mem⟩ := mem_erase.mp hk
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨x k,lt_of_le_of_ne (top k mem) (fun e => ne (distinct e)),rfl⟩)
  simpa only [Module.finrank_pi,size] using li.fintype_card_le_finrank

theorem pivot_cover [Fintype X] {f : X → Y → K} (h : Separated f r) (s : X → ℤ) :
    ∃ B : Finset ℤ, B.card ≤ r ∧ ∀ x, s x ∉ B → f x ∈ Earlier s f x := by
  let T := univ.filter fun x => f x ∉ Earlier s f x
  let B := T.image s
  have reps (i : ↥B) : ∃ x ∈ T, s x = i.val := mem_image.mp i.property
  choose x mem score using reps
  have inj : Function.Injective (fun i => s (x i)) := by
    intro i j same
    exact Subtype.ext ((score i).symm.trans (same.trans (score j)))
  have le := pivot_bound h x inj (fun i => (mem_filter.mp (mem i)).2)
  rw [Fintype.card_coe] at le
  refine ⟨B,le,fun i miss => ?_⟩
  by_contra fail
  exact miss (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,fail⟩,rfl⟩)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
