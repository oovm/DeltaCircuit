import DeltaCircuitAlgebraicComplexity.ValiantSweepComplement

/-! If all neighbourhood sums vanish but the total is nonzero, a
reflexive relation must fail transitivity on the active indices. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset
open scoped Classical

variable {J K : Type} [Field K]

def nearby (S : Finset J) (R : J → J → Prop) (i : J) := S.filter (R i)

theorem closed_sum (S : Finset J) (R : J → J → Prop) (v : J → K)
    (self : ∀ i ∈ S, R i i)
    (step : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, R i j → R j k → R i k)
    (localZero : ∀ i ∈ S, ∑ j ∈ nearby S R i, v j = 0) :
    ∑ j ∈ S, v j = 0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | ne
    · simp [h]
    obtain ⟨i,hi,least⟩ := S.exists_min_image (fun j => (nearby S R j).card) ne
    let T := nearby S R i
    have inside : T ⊆ S := filter_subset _ _
    have mem : i ∈ T := mem_filter.mpr ⟨hi,self i hi⟩
    have same (j) (hj : j ∈ T) : nearby S R j = T := by
      have sub : nearby S R j ⊆ T := by
        intro k hk
        obtain ⟨hs,hjk⟩ := mem_filter.mp hk
        exact mem_filter.mpr ⟨hs,step i hi j (inside hj) k hs (mem_filter.mp hj).2 hjk⟩
      exact eq_of_subset_of_card_le sub (least j (inside hj))
    have strict : S \ T ⊂ S := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hi)).2 mem⟩
    have rest : ∑ j ∈ S \ T, v j = 0 := by
      apply ih _ strict (fun j hj => self j (strict.1 hj))
        (fun j hj k hk l hl => step j (strict.1 hj) k (strict.1 hk) l (strict.1 hl))
      intro j hj
      have js := strict.1 hj
      have eq : nearby (S \ T) R j = nearby S R j \ T := by
        ext k
        simp only [nearby,mem_filter,mem_sdiff,and_assoc,and_comm]
      rw [eq]
      by_cases hit : ∃ k ∈ T, R j k
      · obtain ⟨k,hk,jk⟩ := hit
        have sub : T ⊆ nearby S R j := by
          intro l hl
          have kl : l ∈ nearby S R k := by rwa [same k hk]
          exact mem_filter.mpr ⟨inside hl,step j js k (inside hk) l (inside hl) jk (mem_filter.mp kl).2⟩
        have z := sum_sdiff sub (f := v)
        rw [localZero j js,show ∑ k ∈ T, v k = 0 from localZero i hi,add_zero] at z
        exact z
      · have dis : Disjoint (nearby S R j) T := disjoint_left.mpr
          (fun {k} h ht => hit ⟨k,ht,(mem_filter.mp h).2⟩)
        rw [sdiff_eq_self_of_disjoint dis]
        exact localZero j js
    rw [← sum_sdiff inside,rest,zero_add]
    exact localZero i hi

theorem active_break [Fintype J] (R : J → J → Prop) (v : J → K)
    (self : ∀ i, R i i) (total : ∑ j, v j ≠ 0)
    (localZero : ∀ i, v i ≠ 0 → ∑ j ∈ nearby univ R i, v j = 0) :
    ∃ i j k, v i ≠ 0 ∧ v j ≠ 0 ∧ v k ≠ 0 ∧ R i j ∧ R j k ∧ ¬ R i k := by
  let S := univ.filter fun i => v i ≠ 0
  have nz (i) (hi : i ∈ S) : v i ≠ 0 := (mem_filter.mp hi).2
  have out (i) (hi : i ∉ S) : v i = 0 := by
    by_contra ne
    exact hi (mem_filter.mpr ⟨mem_univ _,ne⟩)
  by_contra no
  apply total
  rw [← sum_subset (subset_univ S) (fun i _ hi => out i hi)]
  apply closed_sum S R v (fun i _ => self i)
  · intro i hi j hj k hk ij jk
    by_contra miss
    exact no ⟨i,j,k,nz i hi,nz j hj,nz k hk,ij,jk,miss⟩
  · intro i hi
    rw [← localZero i (nz i hi)]
    apply sum_subset (filter_subset_filter _ (subset_univ S))
    intro j hj absent
    exact out j (fun h => absent (mem_filter.mpr ⟨h,(mem_filter.mp hj).2⟩))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
