import DeltaCircuitAlgebraicComplexity.ValiantProbeCover

/-! The state has bounded width even after arbitrarily many layers.
Once the scalar space outgrows twice that width, record the outstanding
rows and start again from the current scalar values. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.ProbeSpace
open Submodule Module TrivSqZeroExt Finset
open scoped Classical

variable {K I J Q : Type} [Field K] [Fintype I] [Fintype J] [Fintype Q]

theorem gather (U : Q → Space K I) :
    ∃ V : Space K I, (∀ q, U q ≤ V) ∧ finrank K V ≤ ∑ q, finrank K (U q) := by
  suffices ∀ s : Finset Q, ∃ V : Space K I, (∀ q ∈ s, U q ≤ V) ∧
      finrank K V ≤ ∑ q ∈ s, finrank K (U q) by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥,by simp,by simp⟩
  | @insert q s h ih =>
    obtain ⟨V,hv,dim⟩ := ih
    refine ⟨U q ⊔ V,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | m
      · exact le_sup_left
      · exact (hv i m).trans le_sup_right
    · rw [sum_insert h]
      exact (sup_dim _ _).trans (Nat.add_le_add_left dim _)

variable {A : Space K I} {H : Space K J} {f : Q → Profile K I J}

def weight (Q : Type) [Fintype Q] (A : Space K I) (H : Space K J) :=
  finrank K H + 2 * Fintype.card Q * finrank K A

theorem reset (c : ∀ q, Covered A H (f q)) :
    ∃ B : Space K I, ∃ L : Space K J, (∀ q, Covered B L (f q)) ∧
      finrank K B ≤ 2 * Fintype.card Q ∧ weight Q B L ≤ weight Q A H := by
  by_cases small : finrank K A ≤ 2*Fintype.card Q
  · exact ⟨A,H,c,small,le_rfl⟩
  let B := span K (Set.range fun q => value (f q))
  have size : finrank K B ≤ Fintype.card Q := finrank_range_le_card _
  choose V sizeV saved using fun q => (c q).record
  obtain ⟨S,inc,cap⟩ := gather V
  have bound : finrank K S ≤ Fintype.card Q * finrank K A := by
    apply cap.trans
    simpa using sum_le_card_nsmul univ (fun q => finrank K (V q)) (finrank K A)
      (fun q _ => sizeV q)
  refine ⟨B,H ⊔ S,fun q => Covered.saved (subset_span ⟨q,rfl⟩)
    (fun i => (sup_le_sup_left (inc q) H : H ⊔ V q ≤ H ⊔ S) (saved q i)),by omega,?_⟩
  unfold weight
  have le := Nat.mul_le_mul_left (Fintype.card Q)
    (show 2 * finrank K B ≤ finrank K A by omega)
  have add := sup_dim H S
  calc
    _ ≤ finrank K H + Fintype.card Q * finrank K A +
        Fintype.card Q * (2 * finrank K B) := by
          rw [mul_left_comm (Fintype.card Q) 2,← mul_assoc]
          omega
    _ ≤ finrank K H + Fintype.card Q * finrank K A +
        Fintype.card Q * finrank K A := Nat.add_le_add_left le _
    _ = _ := by ring

theorem Covered.out {x : Profile K I J} (c : Covered A H x) :
    charge x ≤ finrank K H + finrank K A + 2 := by
  obtain ⟨V,dim,saved⟩ := c.record
  let P := span K (Set.range (column x))
  have bound : finrank K P ≤ finrank K H + finrank K A := by
    have inc : span K (Set.range fun i => (x i).snd) ≤ H ⊔ V :=
      span_le.mpr (Set.range_subset_iff.mpr saved)
    have t := finrank_mono inc
    rw [rank_swap] at t
    exact t.trans ((sup_dim H V).trans (Nat.add_le_add_left dim _))
  let U := K ∙ (1 : I → K)
  let W := K ∙ value x
  have sub : space x ≤ P ⊔ U ⊔ W := by
    apply space_le (mem_sup_left (mem_sup_right (mem_span_singleton_self _)))
      (mem_sup_right (mem_span_singleton_self _))
    exact fun j => mem_sup_left (mem_sup_left (show column x j ∈ P from subset_span ⟨j,rfl⟩))
  have a : finrank K U ≤ 1 := line_dim _
  have b : finrank K W ≤ 1 := line_dim _
  have h := sup_dim P U
  exact (charge_le x).trans ((finrank_mono sub).trans ((sup_dim _ _).trans (by omega)))

end DeltaCircuit.AlgebraicComplexity.Valiant.ProbeSpace
