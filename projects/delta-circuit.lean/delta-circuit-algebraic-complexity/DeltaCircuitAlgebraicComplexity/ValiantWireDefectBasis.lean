import DeltaCircuitAlgebraicComplexity.ValiantWireVisibleDefect

/-! Select the correcting factors from the original cut group. Count
lost pivot positions by the rank of the observed defects, not the
number of coordinates or the sum of individual slice ranks. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Shear
open Finset Module Submodule
open scoped Classical

variable {K I V : Type} [Field K] [Fintype I] [AddCommGroup V] [Module K V]

def groupRank (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (G : Finset I) (F : I → V) := finrank K (span K (Set.range fun i : ↥G => F i))

omit [Fintype I] in
theorem select (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (G : Finset I) (F : I → V) :
    ∃ T ⊆ G, T.card = groupRank K G F ∧
      ∀ i ∈ G, F i ∈ span K (Set.range fun j : ↥T => F j) := by
  obtain ⟨B,p,inj,same,li⟩ := exists_linearIndependent' K (fun i : ↥G => F i)
  have : Finite B := Finite.of_injective p inj
  let _ := Fintype.ofFinite B
  let f := fun k => (p k).val
  let T := univ.image f
  have inside (k : B) : f k ∈ T := mem_image_of_mem _ (mem_univ k)
  refine ⟨T,?_,?_,fun i hi => ?_⟩
  · intro i hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    exact (p k).property
  · have one : Function.Injective f := fun k l eq => inj (Subtype.ext eq)
    rw [show T.card = Fintype.card B from (card_image_of_injective _ one).trans card_univ,
      groupRank,← same,finrank_span_eq_card li]
  · have sub : span K (Set.range ((fun i : ↥G => F i) ∘ p)) ≤
        span K (Set.range fun j : ↥T => F j) := by
      apply span_mono
      rintro _ ⟨k,rfl⟩
      exact ⟨⟨f k,inside k⟩,rfl⟩
    rw [same] at sub
    exact sub (subset_span (show F i ∈ Set.range (fun j : ↥G => F j) from ⟨⟨i,hi⟩,rfl⟩))

theorem coefficients (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (G : Finset I) (F : I → V) :
    ∃ S ⊆ G, S.card + groupRank K G F = G.card ∧ ∃ C : I → I → K,
      (∀ i j, j ∉ G → C i j = 0) ∧
      ∀ i ∈ S, F i = ∑ j ∈ univ \ S, C i j • F j := by
  obtain ⟨T,sub,num,gen⟩ := select K G F
  let S := G \ T
  have rep (i : I) (hi : i ∈ S) : ∃ d : ↥T → K, ∑ j, d j • F j = F i :=
    (mem_span_range_iff_exists_fun K (v := fun j : ↥T => F j)).mp
      (gen i (mem_sdiff.mp hi).1)
  choose! d hd using rep
  let C (i j : I) := if h : j ∈ T then d i ⟨j,h⟩ else 0
  refine ⟨S,sdiff_subset,?_,C,fun i j hj => dite_eq_right (mt (@sub j) hj),fun i hi => ?_⟩
  · rw [← num]; exact card_sdiff_add_card_eq_card sub
  have out : T ⊆ univ \ S := fun j hj =>
    mem_sdiff.mpr ⟨mem_univ _,fun hs => (mem_sdiff.mp hs).2 hj⟩
  rw [← sum_subset out (f := fun j => C i j • F j) (fun j _ notin => by simp [C,notin]),
    ← sum_finset_coe]
  exact (hd i hi).symm.trans (sum_congr rfl fun j _ => by simp [C,j.property])

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Shear
