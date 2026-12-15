import DeltaCircuitAlgebraicComplexity.ValiantWireColumnSelection
import Mathlib.Data.Finset.Option

/-! An extra direction can be kept precisely when no tight set forces it.
The representatives in this test are still members of the original sets. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Columns
open Module Submodule Finset
open scoped Classical

variable {K I V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {F : I → Set V}

variable [Fintype I]

theorem Enough.reserve (ok : Enough K F) (x : V)
    (avoid : ∀ S : Finset I, finrank K (pool K F S) = S.card → x ∉ pool K F S) :
    ∃ v : I → V, (∀ i, v i ∈ F i) ∧ LinearIndependent K v ∧
      x ∉ Submodule.span K (Set.range v) := by
  let G : Option I → Set V := fun i => Option.elim i {x} F
  have ext : Enough K G := by
    intro T
    let S := T.eraseNone
    have sub : pool K F S ≤ pool K G T := by
      rw [pool,Submodule.span_le]
      rintro _ ⟨i,hi,hv⟩
      exact inside (mem_eraseNone.mp hi) hv
    have le := Submodule.finrank_mono sub
    have low := ok S
    by_cases hn : none ∈ T
    · have count : S.card + 1 = T.card := by
        rw [show S = T.eraseNone from rfl,card_eraseNone_eq_card_erase]
        exact card_erase_add_one hn
      by_cases tight : finrank K (pool K F S) = S.card
      · have mem : x ∈ pool K G T := inside hn (Set.mem_singleton x)
        have strict : pool K F S < pool K G T :=
          lt_of_le_of_ne sub (fun e => avoid S tight (e.symm ▸ mem))
        have more := Submodule.finrank_lt_finrank_of_lt strict
        omega
      · omega
    · exact (card_eraseNone_of_notMem hn).symm.le.trans (low.trans le)
  obtain ⟨c,hc,ind⟩ := ext.select
  have eq : c none = x := Set.mem_singleton_iff.mp (hc none)
  obtain ⟨ind',out⟩ := linearIndependent_option.mp ind
  rw [eq] at out
  exact ⟨_,fun i => hc (some i),ind',out⟩

theorem tight_forces (v : I → V) (mem : ∀ i, v i ∈ F i) (ind : LinearIndependent K v)
    (S : Finset I) (tight : finrank K (pool K F S) = S.card) :
    pool K F S ≤ Submodule.span K (Set.range v) := by
  let c : ↥S → V := fun i => v i
  have sub : Submodule.span K (Set.range c) ≤ pool K F S := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact inside i.property (mem i)
  have eq : Submodule.span K (Set.range c) = pool K F S := by
    apply Submodule.eq_of_le_of_finrank_le sub
    have ci : LinearIndependent K c := ind.comp _ Subtype.val_injective
    rw [tight,finrank_span_eq_card ci,Fintype.card_coe]
  rw [← eq]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i.val,rfl⟩

theorem Enough.reserve_iff (ok : Enough K F) (x : V) :
    (∃ v : I → V, (∀ i, v i ∈ F i) ∧ LinearIndependent K v ∧
      x ∉ Submodule.span K (Set.range v)) ↔
    ∀ S : Finset I, finrank K (pool K F S) = S.card → x ∉ pool K F S := by
  refine ⟨?_,ok.reserve x⟩
  rintro ⟨v,mem,ind,out⟩ S tight hx
  exact out (tight_forces v mem ind S tight hx)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Columns
