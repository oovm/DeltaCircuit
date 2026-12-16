import DeltaCircuitAlgebraicComplexity.ValiantWireFacingFirst

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}


variable {F : Table E K w} {J : Finset E} {z x y : Input E w}

/-- All binary patterns on J occur in the same offending box. Other
coordinates of the witness may depend on the pattern. -/
theorem First.cube (h : First F z J) (s : E → Bool) :
    ∃ x, sameBox z x ∧ F x ≠ 0 ∧ ∀ e ∈ J, x.1 e = (orient s z).1 e := by
  let b := fun e => if s e then (-1 : K) else 0
  obtain ⟨x,_,hit⟩ := exists_ne_zero_of_sum_ne_zero ((h.translate b).trans_ne h.hit)
  have nz := (mul_ne_zero_iff.mp hit)
  have pair : sameBox z x := by
    by_contra bad
    exact nz.1 (by simp [box,bad])
  obtain ⟨prod,yes⟩ := mul_ne_zero_iff.mp nz.2
  refine ⟨x,pair,yes,fun e he => ?_⟩
  have at_e := prod_ne_zero_iff.mp prod e he
  have ne := (mem_filter.mp (h.inside he)).2
  rcases pair e with p | p <;> cases hs : s e <;>
    simp [mark,b,orient,p.1,hs,ne,Ne.symm ne] at at_e ⊢

omit [Fintype E] in
theorem sameBox.other (h : sameBox z x) (g : sameBox z y) (e : E)
    (ne : x.1 e ≠ y.1 e) : x.1 e = y.2 e ∧ x.2 e = y.1 e := by
  rcases h e with p|p <;> rcases g e with q|q <;> grind

theorem sameBox.splice_le (h : sameBox z x) (g : sameBox z y) (c : Ends E Bool) :
    mismatch (splice c x y) ⊆ mismatch z := by
  intro e he
  have diff := (mem_filter.mp he).2
  refine mem_filter.mpr ⟨mem_univ _,fun eq => diff ?_⟩
  rcases h e with p|p <;> rcases g e with q|q <;> simp [splice,p.1,p.2,q.1,q.2,eq]

theorem sameBox.splice_lt (h : sameBox z x) (g : sameBox z y) (c : Ends E Bool)
    (e : E) (cross : c.1 e ≠ c.2 e) (ne : x.1 e ≠ y.1 e) :
    (mismatch (splice c x y)).card < (mismatch z).card := by
  obtain ⟨left,right⟩ := h.other g e ne
  have diff : z.1 e ≠ z.2 e := by
    rcases h e with p|p <;> rcases g e with q|q <;> grind
  apply card_lt_card
  refine ⟨h.splice_le g c,fun sub => ?_⟩
  have bad := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ e,diff⟩))).2
  cases hs : c.1 e <;> cases ht : c.2 e <;>
    simp [splice,hs,ht,left,right] at cross bad

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
