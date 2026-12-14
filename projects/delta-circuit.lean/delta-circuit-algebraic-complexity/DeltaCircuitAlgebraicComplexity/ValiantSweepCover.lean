import DeltaCircuitAlgebraicComplexity.ValiantSweepStep

/-! A whole ordered family can be swept away. At most r exceptional
scores per step are charged, even when the original summands cancel. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset
open scoped Classical

variable {J X D K : Type} [Field K] [Fintype X] [Fintype D]
  {total : X → ℤ} {P : J → Region X total} {r n : J → ℕ} {path : D → X}

def live (path : D → X) (g : X → K) := univ.filter fun i => g (path i) ≠ 0

omit [Fintype X] in
theorem drop (P : Region X total) (B : Finset ℤ) {m : ℕ}
    (thin : ∀ t, (univ.filter fun i => P.score (path i) = t).card ≤ m)
    {f g : X → K} (agree : ∀ i, P.score (path i) ∉ B → g (path i) = f (path i)) :
    (live path f).card ≤ (live path g).card + B.card * m := by
  let fiber := fun t => univ.filter fun i => P.score (path i) = t
  have sub : live path f ⊆ live path g ∪ B.biUnion fiber := by
    intro i hi
    by_cases h : P.score (path i) ∈ B
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_,h,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
        fun hzero => (mem_filter.mp hi).2 ((agree i h).symm.trans hzero)⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le_card_mul _ _ _ (fun t _ => thin t)) _))

theorem cover (S : Finset J) (a : X) (level : J → ℕ)
    (compatible : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → level i ≤ level j →
      Inside (P i) (P j) ∨ Apart (P i) (P j))
    (atZero : ∀ d, total (path d) = 0)
    (thin : ∀ i ∈ S, ∀ t, (univ.filter fun d => (P i).score (path d) = t).card ≤ n i)
    (f : J → X → K) (low : ∀ i ∈ S, Cost (P i) (f i) (r i))
    (neg : ∀ z, total z < 0 → ∑ i ∈ S, f i z = 0) :
    (live path (fun z => ∑ i ∈ S, f i z)).card ≤ ∑ i ∈ S, r i * n i := by
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with empty | has
    · simp [empty,live]
    obtain ⟨j,hj,minimal⟩ := S.exists_min_image level has
    obtain ⟨B,w,le,killed,stable⟩ := step (P j) a (low j hj)
    let g := fun i => sweep (P j) a B w (f i)
    have eq (z : X) : ∑ i ∈ S.erase j, g i z =
        sweep (P j) a B w (fun u => ∑ i ∈ S, f i u) z := by
      rw [sweep_sum,← sum_erase_add _ _ hj,killed,Pi.zero_apply,add_zero]
    have sub := erase_subset j S
    have good (i) (hi : i ∈ S.erase j) : Cost (P i) (g i) (r i) :=
      preserve (compatible j hj i (sub hi) (mem_erase.mp hi).1.symm (minimal i (sub hi)))
        (low i (sub hi)) a B w
    have neg' (z) (hz : total z < 0) : ∑ i ∈ S.erase j, g i z = 0 := by
      rw [eq,stable _ neg z hz.le,neg z hz,ite_self]
    have next := ih _ (erase_ssubset hj)
      (fun i hi j hj => compatible i (sub hi) j (sub hj))
      (fun i hi => thin i (sub hi)) g good neg'
    have same (d) (hd : (P j).score (path d) ∉ B) :
        ∑ i ∈ S.erase j, g i (path d) = ∑ i ∈ S, f i (path d) := by
      rw [eq,stable _ neg _ (atZero d).le,ite_eq_right hd]
    apply (drop (P j) B (thin j hj) (g := fun z => ∑ i ∈ S.erase j, g i z) same).trans
    rw [← sum_erase_add _ _ hj]
    exact Nat.add_le_add next (Nat.mul_le_mul_right _ le)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
