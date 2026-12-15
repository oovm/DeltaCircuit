import DeltaCircuitAlgebraicComplexity.ValiantWireColumnPool
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Select one actual vector per index by fixing choices one at a time.
At each step avoid the span of the largest tight set omitting the index. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Columns
open Module Submodule Finset
open scoped Classical

variable {K I V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {F : I → Set V}

variable [Fintype I]

theorem Enough.fix_one (ok : Enough K F) (i : I) :
    ∃ v ∈ F i, Enough K (Function.update F i {v}) := by
  obtain ⟨T,out,eq,maximal⟩ := ok.largest i
  have ex : ∃ v ∈ F i, v ∉ pool K F T := by
    by_contra! all
    have sub : pool K F (insert i T) ≤ pool K F T := by
      rw [pool,Submodule.span_le]
      rintro x ⟨j,hj,hx⟩
      rcases mem_insert.mp hj with rfl|mem
      · exact all x hx
      · exact inside mem hx
    have bad := (ok _).trans (Submodule.finrank_mono sub)
    rw [card_insert_of_notMem out,eq] at bad
    omega
  obtain ⟨v,hv,avoid⟩ := ex
  let G := Function.update F i {v}
  have keep (S : Finset I) (miss : i ∉ S) : pool K F S ≤ pool K G S := by
    rw [pool,Submodule.span_le]
    rintro x ⟨j,hj,hx⟩
    apply inside hj
    rwa [show G j = F j from Function.update_of_ne (show j ≠ i from fun e => miss (e ▸ hj)) _ _]
  refine ⟨v,hv,fun S => ?_⟩
  by_cases hi : i ∈ S
  · let R := S.erase i
    have lt : pool K F R ≤ pool K G S :=
      (keep R (notMem_erase _ _)).trans (mono (erase_subset _ _))
    have size : R.card + 1 = S.card := card_erase_add_one hi
    have lo := ok R
    by_cases tight : finrank K (pool K F R) = R.card
    · have miss : v ∉ pool K F R := fun here =>
        avoid (mono (maximal R (notMem_erase _ _) tight) here)
      have mem : v ∈ pool K G S := inside hi (by simp [G])
      have strict : pool K F R < pool K G S :=
        lt_of_le_of_ne lt (fun e => miss (e.symm ▸ mem))
      have more := Submodule.finrank_lt_finrank_of_lt strict
      change S.card ≤ finrank K (pool K G S)
      omega
    · exact le_trans (show S.card ≤ finrank K (pool K F R) by omega)
        (Submodule.finrank_mono lt)
  · exact (ok S).trans (Submodule.finrank_mono (keep S hi))

theorem Enough.freeze (ok : Enough K F) (S : Finset I) :
    ∃ G : I → Set V, Enough K G ∧ (∀ i, G i ⊆ F i) ∧ ∀ i ∈ S, ∃ v, G i = {v} := by
  induction S using Finset.induction_on with
  | empty => exact ⟨F,ok,fun _ => Set.Subset.rfl,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨G,enough,sub,one⟩ := ih
    obtain ⟨v,hv,next⟩ := enough.fix_one i
    refine ⟨_,next,fun j => ?_,fun j hj => ?_⟩
    · by_cases eq : j = i
      · subst j
        rw [Function.update_self]
        exact Set.singleton_subset_iff.mpr (sub _ hv)
      · rw [Function.update_of_ne eq]
        exact sub j
    · rcases mem_insert.mp hj with rfl|mem
      · exact ⟨v,Function.update_self ..⟩
      · rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ mem))]
        exact one j mem

theorem Enough.select (ok : Enough K F) :
    ∃ v : I → V, (∀ i, v i ∈ F i) ∧ LinearIndependent K v := by
  obtain ⟨G,full,sub,one⟩ := ok.freeze univ
  choose v eq using fun i => one i (mem_univ i)
  refine ⟨v,fun i => sub i (by rw [eq]; exact Set.mem_singleton _),?_⟩
  have le : pool K G univ ≤ Submodule.span K (Set.range v) := by
    apply Submodule.span_mono
    rintro x ⟨i,_,hx⟩
    rw [eq] at hx
    exact ⟨i,(Set.mem_singleton_iff.mp hx).symm⟩
  apply linearIndependent_iff_card_le_finrank_span.mpr
  exact (card_univ.symm.le.trans (full univ)).trans (Submodule.finrank_mono le)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Columns
