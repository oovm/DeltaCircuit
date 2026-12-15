import DeltaCircuitAlgebraicComplexity.ValiantCrossTriangle
import Mathlib.Data.Sym.Card

/-! One row per unordered pair spans every alternating block over an arbitrary field. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I J : Type} [Field K] [LinearOrder I] [Fintype I] [Fintype J] [DecidableEq J]

abbrev Oriented (I : Type) [LinearOrder I] := {p : I × I // p.1 < p.2}

theorem oriented_bound (I : Type) [LinearOrder I] [Fintype I] :
    Fintype.card (Oriented I) ≤ (Fintype.card I).choose 2 := by
  let f : Oriented I → {z : Sym2 I // ¬ z.IsDiag} :=
    fun p => ⟨s(p.val.1,p.val.2),fun h => p.property.ne (Sym2.mk_isDiag_iff.mp h)⟩
  rw [← Sym2.card_subtype_not_diag]
  apply Fintype.card_le_of_injective f
  intro p q h
  rcases Sym2.mk_eq_mk_iff (p := p.val) (q := q.val) |>.mp (congrArg Subtype.val h) with e | e
  · exact Subtype.ext e
  · have a := p.property
    rw [e] at a
    exact (lt_asymm a q.property).elim

/-- An alternating pair of row indices contributes at most one dimension
per unordered pair, even in characteristic two. -/
theorem alternating_bound (M : EndMat (I × (I × J)) K)
    (zero : ∀ i a, M.row (i,i,a) = 0)
    (alt : ∀ i j a, M.row (i,j,a) = -M.row (j,i,a)) :
    M.rank ≤ (Fintype.card I).choose 2 * Fintype.card J := by
  let f (p : Oriented I × J) := M.row (p.1.val.1,p.1.val.2,p.2)
  let W := Submodule.span K (Set.range f)
  have gen (i j : I) (a : J) (h : i < j) : M.row (i,j,a) ∈ W :=
    Submodule.subset_span ⟨(⟨(i,j),h⟩,a),rfl⟩
  have sub : Submodule.span K (Set.range M.row) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j,a⟩,rfl⟩
    change M.row (i,j,a) ∈ W
    rcases lt_trichotomy i j with h|h|h
    · exact gen i j a h
    · rw [h,zero]
      exact W.zero_mem
    · rw [alt]
      exact W.neg_mem (gen j i a h)
  rw [rank_eq_finrank_span_row]
  have cap : Module.finrank K W ≤ Fintype.card (Oriented I × J) := finrank_range_le_card f
  rw [Fintype.card_prod] at cap
  exact (Submodule.finrank_mono sub).trans
    (cap.trans (Nat.mul_le_mul_right _ (oriented_bound I)))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
