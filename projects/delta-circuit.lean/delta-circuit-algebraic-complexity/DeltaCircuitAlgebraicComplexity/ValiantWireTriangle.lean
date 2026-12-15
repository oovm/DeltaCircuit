import DeltaCircuitAlgebraicComplexity.ValiantWireGain

/-! Successively charge a triangular number of independent directions
for each cut. The same ambient space is used throughout the argument. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset Module Submodule
open scoped Classical

variable {K E I H : Type} [Field K] [Fintype E] [Fintype I] [Fintype H] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

theorem Least.triangle (h : Least m o a u v) (W : Submodule K (Table E K w))
    (S R : Finset I) (sub : S ⊆ R)
    (same : ∀ i ∈ S, ∀ j ∈ S, a i = a j)
    (inside : ∀ i ∈ S, ∀ j ∈ S, piece (a i) o (u i) (v j) ∈ W) :
    mass W o a u v R + (S.card+1).choose 2 ≤ mass W o a u v (R \ S) := by
  induction S using Finset.strongInductionOn generalizing R with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · simp [Nat.choose]
    obtain ⟨i,hi,gain⟩ := h.gain W S R ne sub same inside
    have rest := ih (S.erase i) (erase_ssubset hi) (R.erase i) (erase_subset_erase i sub)
      (fun j hj l hl => same j (mem_erase.mp hj).2 l (mem_erase.mp hl).2)
      (fun j hj l hl => inside j (mem_erase.mp hj).2 l (mem_erase.mp hl).2)
    have diff : R.erase i \ S.erase i = R \ S := by
      ext j
      by_cases e : j = i
      · simp [e,hi]
      · simp [e]
    rw [diff,card_erase_add_one hi] at rest
    have size : (S.card+1).choose 2 = S.card + S.card.choose 2 := by
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
    rw [size,← add_assoc]
    exact (Nat.add_le_add_right gain _).trans rest

def multiplicity (g : I → H) (l : H) := (univ.filter fun i => g i = l).card

theorem Least.groups (h : Least m o a u v) (W : Submodule K (Table E K w))
    (g : I → H) (same : ∀ i j, g i = g j → a i = a j)
    (inside : ∀ i j, g i = g j → piece (a i) o (u i) (v j) ∈ W) :
    (∑ l : H, (multiplicity g l+1).choose 2) ≤ finrank K W := by
  let R (s : Finset H) := univ.filter fun i => g i ∈ s
  let B (l : H) := univ.filter fun i => g i = l
  have bound (s : Finset H) :
      mass W o a u v (R s) + (∑ l ∈ s, ((B l).card+1).choose 2) ≤ finrank K W := by
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty,add_zero]
      exact Submodule.finrank_mono inf_le_left
    | insert l s fresh ih =>
      have sub : B l ⊆ R (insert l s) := by
        intro i hi
        simp [R,(mem_filter.mp hi).2]
      have eq : R (insert l s) \ B l = R s := by
        ext i
        by_cases e : g i = l
        · simp [R,B,e,fresh]
        · simp [R,B,e]
      have add := h.triangle W (B l) (R (insert l s)) sub
        (fun i hi j hj => same i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
        (fun i hi j hj => inside i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
      rw [eq] at add
      rw [sum_insert fresh,← add_assoc]
      exact (Nat.add_le_add_right add _).trans ih
  exact (Nat.le_add_left _ _).trans (bound univ)

/-- A global lower bound in the span of the actual cross-products. -/
theorem Least.cross_dimension (h : Least m o a u v) :
    let W := span K {F | ∃ i j, a i = a j ∧ F = piece (a i) o (u i) (v j)}
    (∑ c : Ends E Bool, (multiplicity a c+1).choose 2) ≤ finrank K W := by
  intro W
  exact h.groups W a (fun _ _ e => e)
    (fun i j e => subset_span ⟨i,j,e,rfl⟩)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
