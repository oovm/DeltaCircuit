import DeltaCircuitAlgebraicComplexity.ValiantWireHeavierSource

/-! Record how an exact rank transfer changes each cut multiplicity.
The outside factors may be rewritten, but their cut labels stay fixed. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

variable {c d : Ends E Bool} {S : Finset I}

theorem Concentrated.transfer_counts (h : Concentrated m o a u v)
    (wide : m ≤ crossings d) (side : I → Bool)
    {G : Table E K w} (mem : G ∈ outside S o a u v side)
    (small : cutRank d (agree K - G) ≤ S.card) :
    ∃ n : Ends E Bool → ℕ, (∑ e, (n e)^2) ≤ concentration a ∧
      ∀ e, n e + (S.filter fun i => a i = e).card =
        multiplicity a e + if d = e then S.card else 0 := by
  have eqrank := le_antisymm small (h.toLeast.residual S side mem d wide)
  obtain ⟨f,rfl⟩ := mem
  let R := (univ : Finset I) \ S
  let H := partners o a u v R side f
  obtain ⟨T,ft,U,V,size,fac⟩ := factor_cut d (agree K - H) o
  have sz : Fintype.card T = S.card := size.trans eqrank
  let C : ↥R ⊕ T → Ends E Bool := Sum.elim (fun i => a i) (fun _ => d)
  let left (i : ↥R) := if side i then f i else u i
  let right (i : ↥R) := if side i then v i else f i
  have len : Fintype.card (↥R ⊕ T) = Fintype.card I := by
    rw [Fintype.card_sum,Fintype.card_coe,sz,← card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ S)
  have opt : Least m o C (Sum.elim left U) (Sum.elim right V) := by
    refine ⟨?_,?_,fun b sum => len.le.trans (h.minimal b sum)⟩
    · rintro (i|j)
      · exact h.wide i
      · exact wide
    intro z
    have first : (∑ i : ↥R, piece (a i) o (left i) (right i) z) = H z := by
      change _ = (∑ j ∈ R, replace (a j) o (u j) (v j) (side j) (f j)) z
      rw [Finset.sum_apply,← sum_finset_coe (fun j => replace (a j) o (u j) (v j) (side j) (f j) z) R]
      apply sum_congr rfl
      intro i _
      cases e : side i <;> simp [left,right,replace,e]
    rw [Fintype.sum_sum_type]
    simp only [C,Sum.elim_inl,Sum.elim_inr,first]
    change agree K z = H z + ∑ j, U j (splice d z o) * V j (splice d o z)
    rw [← fac,Pi.sub_apply,add_sub_cancel]
  refine ⟨multiplicity C,h.peak _ _ _ _ opt len.le,fun e => ?_⟩
  let p : I → ℕ := fun i => if a i = e then 1 else 0
  have part : (∑ i : ↥R, p i) + (∑ i ∈ S, p i) = ∑ i, p i := by
    rw [← sum_sdiff (f := p) (subset_univ S)]
    exact congrArg (fun z => z + ∑ i ∈ S, p i) (sum_finset_coe p R)
  let q : Ends E Bool → ℕ := fun z => if z = e then 1 else 0
  have count {D : Type} (g : D → Ends E Bool) (A : Finset D) :
      (A.filter fun i => g i = e).card = ∑ i ∈ A, q (g i) := by
    rw [card_filter]
  have mult {D : Type} [Fintype D] (g : D → Ends E Bool) :
      multiplicity g e = ∑ i, q (g i) := by
    rw [← count,multiplicity]
    congr 1
    ext i
    simp
  rw [mult,mult,count,Fintype.sum_sum_type]
  change ((∑ i : ↥R, p i) + ∑ _ : T, q d) + (∑ i ∈ S, p i) =
    (∑ i, p i) + if d = e then S.card else 0
  have const : (∑ _ : T, q d) = if d = e then S.card else 0 := by
    by_cases same : d = e <;> simp [same,sz,q]
  rw [const,add_right_comm]
  exact congrArg (fun z => z + (if d = e then S.card else 0)) part

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
