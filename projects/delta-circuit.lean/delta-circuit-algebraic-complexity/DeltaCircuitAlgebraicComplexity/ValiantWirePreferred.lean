import DeltaCircuitAlgebraicComplexity.ValiantWireResidualRank

/-! Break ties only after minimizing the true number of products.
The secondary score can be chosen before the minimum is constructed. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w b : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

structure Preferred (cost : Ends E Bool → ℕ) (m : ℕ) (o : Input E w)
    (a : I → Ends E Bool) (u v : I → Table E K w) : Prop extends Least m o a u v where
  best : ∀ (J : Type) [Fintype J] (c : J → Ends E Bool) (U V : J → Table E K w),
    (∀ j, m ≤ crossings (c j)) →
    (∀ z, agree K z = ∑ j, piece (c j) o (U j) (V j) z) →
    Fintype.card J ≤ Fintype.card I → (∑ i, cost (a i)) ≤ ∑ j, cost (c j)

theorem choose_preferred (h : WireSum K E m w b) (o : Input E w)
    (cost : Ends E Bool → ℕ) :
    ∃ (J : Type) (_ : Fintype J) (c : J → Ends E Bool) (U V : J → Table E K w),
      Fintype.card J ≤ b ∧ Preferred cost m o c U V := by
  let possible (s : ℕ) := ∃ (J : Type) (_ : Fintype J) (c : J → Ends E Bool)
    (U V : J → Table E K w), Least m o c U V ∧ ∑ j, cost (c j) = s
  have ex : ∃ s, possible s := by
    obtain ⟨J,fJ,c,U,V,_,opt⟩ := choose_minimum h o
    exact ⟨_,J,fJ,c,U,V,opt,rfl⟩
  obtain ⟨J,fJ,c,U,V,opt,eq⟩ := Nat.find_spec ex
  refine ⟨J,fJ,c,U,V,opt.minimal _ h,opt,?_⟩
  intro T ft d X Y wide total count
  rw [eq]
  exact Nat.find_min' ex ⟨T,ft,d,X,Y,⟨wide,total,fun n sum => count.trans
    (opt.minimal n sum)⟩,rfl⟩

/-- A simultaneous replacement may use a different cut at every new
index. Only surviving partners are charged at their original cuts. -/
theorem Preferred.exchange (h : Preferred cost m o a u v) (S : Finset I)
    (side : I → Bool) {G : Table E K w} (mem : G ∈ outside S o a u v side)
    {J : Type} [Fintype J] (d : J → Ends E Bool) (U V : J → Table E K w)
    (wide : ∀ j, m ≤ crossings (d j))
    (eq : ∀ z, agree K z - G z = ∑ j, piece (d j) o (U j) (V j) z)
    (size : Fintype.card J ≤ S.card) :
    (∑ i ∈ S, cost (a i)) ≤ ∑ j, cost (d j) := by
  obtain ⟨f,rfl⟩ := mem
  let R := (univ : Finset I) \ S
  let left (i : ↥R) := if side i then f i else u i
  let right (i : ↥R) := if side i then v i else f i
  have count : R.card + S.card = Fintype.card I := by
    rw [← card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ S)
  have bound := h.best (↥R ⊕ J) (Sum.elim (fun i => a i) d)
    (Sum.elim left U) (Sum.elim right V)
    (by rintro (i|j); exact h.wide i; exact wide j) (by
      intro z
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl,Sum.elim_inr]
      rw [← eq]
      have first : (∑ i : ↥R, piece (a i) o (left i) (right i) z) =
          partners o a u v R side f z := by
        change _ = (∑ i ∈ R, replace (a i) o (u i) (v i) (side i) (f i)) z
        rw [Finset.sum_apply,← sum_finset_coe (fun i => replace (a i) o (u i) (v i) (side i) (f i) z) R]
        apply sum_congr rfl
        intro i _
        cases e : side i <;> simp [replace,left,right,e]
      rw [first,add_sub_cancel]) (by rw [Fintype.card_sum,Fintype.card_coe]; omega)
  rw [Fintype.sum_sum_type,← sum_sdiff (subset_univ S)] at bound
  simp only [Sum.elim_inl,Sum.elim_inr] at bound
  rw [← sum_finset_coe (fun i => cost (a i)) (univ \ S)] at bound
  exact Nat.le_of_add_le_add_left bound

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
