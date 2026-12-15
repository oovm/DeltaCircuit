import DeltaCircuitAlgebraicComplexity.ValiantWireTriangle
import DeltaCircuitAlgebraicComplexity.ValiantWireActualRank

/-! In a minimum sum, an arbitrary repair of the outside partners
cannot make the residual cheaper on *any* admissible cut. On the
original cut of a homogeneous group the bound is exact. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

theorem Least.residual (h : Least m o a u v) (S : Finset I) (side : I → Bool)
    {G : Table E K w} (mem : G ∈ outside S o a u v side)
    (c : Ends E Bool) (wide : m ≤ crossings c) :
    S.card ≤ cutRank c (agree K - G) := by
  obtain ⟨f,rfl⟩ := mem
  let R := (univ : Finset I) \ S
  let H := partners o a u v R side f
  obtain ⟨T,ft,U,V,size,fac⟩ := factor_cut c (agree K - H) o
  have sum : Products K E m w (R.card + Fintype.card T) o := by
    let left (i : ↥R) := if side i then f i else u i
    let right (i : ↥R) := if side i then v i else f i
    refine ⟨↥R ⊕ T,inferInstance,Sum.elim (fun i => a i) (fun _ => c),
      Sum.elim left U,Sum.elim right V,by simp,?_,?_⟩
    · rintro (i|t)
      · exact h.wide i
      · exact wide
    · intro z
      rw [Fintype.sum_sum_type]
      have first : (∑ i : ↥R, left i (splice (a i) z o) * right i (splice (a i) o z)) =
          H z := by
        change (∑ i : ↥R, left i (splice (a i) z o) * right i (splice (a i) o z)) = (∑ j ∈ R, replace (a j) o (u j) (v j) (side j) (f j)) z
        rw [Finset.sum_apply,← sum_finset_coe (fun j => replace (a j) o (u j) (v j) (side j) (f j) z) R]
        apply Finset.sum_congr rfl
        intro j _
        by_cases e : side j = true <;> simp [left,right,e,replace,piece]
      simp only [Sum.elim_inl,Sum.elim_inr]
      rw [first,← fac,Pi.sub_apply,add_sub_cancel]
  have lo := h.minimal _ ((products_iff o).mp sum)
  have count : R.card + S.card = Fintype.card I := by
    rw [← card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ S)
  change S.card ≤ cutRank c (agree K - H)
  omega

theorem Least.attains (h : Least m o a u v) (S : Finset I) (side : I → Bool)
    (c : Ends E Bool) (wide : m ≤ crossings c) (same : ∀ i ∈ S, a i = c) :
    ∃ G ∈ outside S o a u v side, cutRank c (agree K - G) = S.card := by
  let F := fun i => piece (a i) o (u i) (v i)
  let R := (univ : Finset I) \ S
  let G := ∑ j ∈ R, F j
  have mem : G ∈ outside S o a u v side := by
    refine ⟨fun i => if side i then u i else v i,?_⟩
    apply sum_congr rfl
    intro i _
    cases e : side i <;> simp [F,replace,e]
  have eq : agree K - G = ∑ i ∈ S, F i := by
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm,sum_sdiff (subset_univ S)]
    funext z
    rw [Finset.sum_apply]
    exact h.total z
  refine ⟨G,mem,le_antisymm ?_ (h.residual S side mem c wide)⟩
  rw [eq]
  apply cutRank_le
  have low (i) (hi : i ∈ S) : Separated (fun x y => F i (splice c x y)) 1 := by
    simp only [F,piece,same i hi,splice_left,splice_right]
    exact Separated.single _ _
  simpa only [Finset.sum_apply,sum_const,smul_eq_mul,mul_one] using
    Chain.Live.separated_batch (F := fun i x y => F i (splice c x y)) (r := fun _ => 1) S low

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
