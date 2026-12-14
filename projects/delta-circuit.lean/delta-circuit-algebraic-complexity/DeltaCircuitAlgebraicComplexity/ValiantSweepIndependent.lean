import DeltaCircuitAlgebraicComplexity.ValiantSweepRigidFormula

/-! A proper subfamily has independent response columns even after
erasures. Only rows on which it has a nonzero entry are counted. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset
open scoped Classical

variable {J X K : Type} [Field K] [Fintype J] [Fintype X]
  {g : J → X → K} {bad : X → Prop} {v : J → K} {p : J}
  {n : ℕ} {T : Finset J} {D : Finset X}

def seen (g : J → X → K) (bad : X → Prop) (T : Finset J) :=
  univ.filter fun x => bad x ∧ ∃ i ∈ T, g i x ≠ 0

theorem surviving_columns (rigid : Rigid g bad ∅ n p v)
    (proper : T ⊂ used v) (small : D.card ≤ n) :
    LinearIndependent K (fun i : ↥T => fun x : ↥(seen g bad T \ D) => g i.val x.val) := by
  rw [Fintype.linearIndependent_iff]
  intro a rel
  let u := fun i => if hi : i ∈ T then a ⟨i,hi⟩ else 0
  have quiet : Silent g bad (∅ ∪ D) u := by
    intro x hx out
    have keep : x ∉ D := fun h => out (mem_union_right _ h)
    have eq : combine g u x = ∑ i : ↥T, a i * g i.val x := by
      have restrict : (∑ i ∈ T, u i * g i x) = combine g u x :=
        sum_subset (subset_univ _) (fun i _ hi => by simp [u,hi])
      rw [← restrict,← sum_coe_sort T (fun i => u i * g i x)]
      exact sum_congr rfl fun i _ => by simp [u,i.property]
    rw [eq]
    by_cases hit : x ∈ seen g bad T
    · let z : ↥(seen g bad T \ D) := ⟨x,mem_sdiff.mpr ⟨hit,keep⟩⟩
      let ev : (↥(seen g bad T \ D) → K) →ₗ[K] K := LinearMap.proj z
      have atz := congrArg ev rel
      rw [map_sum,map_zero] at atz
      exact atz
    · apply sum_eq_zero
      intro i _
      have zero : g i.val x = 0 := by
        by_contra nz
        exact hit (mem_filter.mpr ⟨mem_univ _,hx,i.val,i.property,nz⟩)
      rw [zero,mul_zero]
  have sub (i) (zero : v i = 0) : u i = 0 := by
    have out : i ∉ T := fun hi => (mem_filter.mp (proper.1 hi)).2 zero
    simp [u,out]
  have scale := rigid.2.2 D small u quiet sub
  obtain ⟨j,hj,out⟩ := not_subset.mp proper.2
  have zero : u p = 0 := by
    have prod : u p * v j = 0 := (scale j).symm.trans (by simp [u,out])
    exact (mul_eq_zero.mp prod).resolve_right (mem_filter.mp hj).2
  intro i
  have eq := (scale i.val).trans (by rw [zero,zero_mul] : u p * v i.val = 0)
  simpa [u,i.property] using eq

theorem surviving_count (rigid : Rigid g bad ∅ n p v)
    (proper : T ⊂ used v) (small : D.card ≤ n) :
    T.card ≤ (seen g bad T \ D).card := by
  have le := (surviving_columns rigid proper small).fintype_card_le_finrank
  simpa only [Module.finrank_pi,Fintype.card_coe] using le

theorem seen_bound (rigid : Rigid g bad ∅ n p v)
    (proper : T ⊂ used v) (ne : T.Nonempty) :
    n + T.card ≤ (seen g bad T).card := by
  have aux (s : Finset X) (k : ℕ) (le : k ≤ s.card) : ∃ A ⊆ s, A.card = k := by
    induction k generalizing s with
    | zero => exact ⟨∅,empty_subset _,card_empty⟩
    | succ k ih =>
      obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < s.card)
      obtain ⟨A,sub,num⟩ := ih (s.erase x) (by rw [card_erase_of_mem hx]; omega)
      have out : x ∉ A := fun h => (mem_erase.mp (sub h)).1 rfl
      exact ⟨insert x A,insert_subset hx (sub.trans (erase_subset _ _)),by
        rw [card_insert_of_notMem out,num]⟩
  have pos := card_pos.mpr ne
  have large : n < (seen g bad T).card := by
    by_contra! h
    have le := surviving_count rigid proper h
    rw [sdiff_self] at le
    change T.card ≤ 0 at le
    omega
  obtain ⟨A,sub,sz⟩ := aux _ n large.le
  have bound := surviving_count rigid proper sz.le
  rw [card_sdiff_of_subset sub,sz] at bound
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
