import DeltaCircuitAlgebraicComplexity.ValiantWireSplitDimension

/-! Tight index sets and actual column choices. These lemmas concern
the vectors in each family, not arbitrary vectors in their spans. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Columns
open Module Submodule Finset
open scoped Classical

variable {K I V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {F : I → Set V}

def pool (K : Type) [Field K] [Module K V] (F : I → Set V) (S : Finset I) :=
  Submodule.span K {v | ∃ i ∈ S, v ∈ F i}

def Enough (K : Type) [Field K] [Module K V] (F : I → Set V) : Prop :=
  ∀ S : Finset I, S.card ≤ finrank K (pool K F S)

omit [FiniteDimensional K V] in
theorem inside {S : Finset I} {i : I} (hi : i ∈ S) {v : V} (hv : v ∈ F i) :
    v ∈ pool K F S := Submodule.subset_span (show v ∈ {x | ∃ j ∈ S, x ∈ F j} from ⟨i,hi,hv⟩)

omit [FiniteDimensional K V] in
theorem mono {S T : Finset I} (sub : S ⊆ T) : pool K F S ≤ pool K F T := by
  refine Submodule.span_mono ?_
  rintro _ ⟨i,hi,hv⟩
  exact ⟨i,sub hi,hv⟩

omit [FiniteDimensional K V] in
theorem pool_union (K : Type) [Field K] [Module K V] (F : I → Set V) (S T : Finset I) :
    pool K F (S ∪ T) = pool K F S ⊔ pool K F T := by
  apply le_antisymm
  · rw [pool,Submodule.span_le]
    rintro v ⟨i,hi,hv⟩
    rcases mem_union.mp hi with hs|ht
    · exact Submodule.mem_sup_left (inside hs hv)
    · exact Submodule.mem_sup_right (inside ht hv)
  · exact sup_le (mono subset_union_left) (mono subset_union_right)

theorem Enough.tight_union (ok : Enough K F) {S T : Finset I}
    (hs : finrank K (pool K F S) = S.card) (ht : finrank K (pool K F T) = T.card) :
    finrank K (pool K F (S ∪ T)) = (S ∪ T).card := by
  have lower := ok (S ∪ T)
  have bound : (S ∩ T).card ≤ finrank K (pool K F S ⊓ pool K F T : Submodule K V) :=
    (ok _).trans (Submodule.finrank_mono (le_inf (mono inter_subset_left) (mono inter_subset_right)))
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (pool K F S) (pool K F T)
  rw [hs,ht,← pool_union] at dim
  have count := card_union_add_card_inter S T
  omega

theorem Enough.largest [Fintype I] (ok : Enough K F) (i : I) :
    ∃ T : Finset I, i ∉ T ∧ finrank K (pool K F T) = T.card ∧
      ∀ S : Finset I, i ∉ S → finrank K (pool K F S) = S.card → S ⊆ T := by
  let A := univ.filter fun S : Finset I => i ∉ S ∧ finrank K (pool K F S) = S.card
  have bottom : pool K F ∅ = ⊥ := by
    apply eq_bot_iff.mpr
    rw [pool,Submodule.span_le]
    rintro _ ⟨j,hj,_⟩
    exact (notMem_empty j hj).elim
  have empty : ∅ ∈ A := mem_filter.mpr ⟨mem_univ _,notMem_empty _,by rw [bottom,finrank_bot,card_empty]⟩
  obtain ⟨T,hT,maximal⟩ := exists_max_image A Finset.card ⟨_,empty⟩
  obtain ⟨out,eq⟩ := (mem_filter.mp hT).2
  refine ⟨T,out,eq,fun S miss tight => ?_⟩
  have within : S ∪ T ∈ A := mem_filter.mpr ⟨mem_univ _,by simp [miss,out],ok.tight_union tight eq⟩
  have same := eq_of_subset_of_card_le subset_union_right (maximal _ within)
  exact (show S ⊆ S ∪ T from subset_union_left).trans same.ge

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Columns
