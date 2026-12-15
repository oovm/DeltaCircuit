import DeltaCircuitAlgebraicComplexity.ValiantCrossStripTransport

/-! Count all independent products inside the original four-terminal implementation. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype I] [DecidableEq I] [Nonempty Q]

/-- At the two square budgets, a single invertible off-diagonal
block forces one independent binary choice per remaining address. -/
theorem Joint.exponential {F G : EndMat (I × Q) K} (h : Joint F G)
    (cf : F.rank ≤ Fintype.card Q) (cg : G.rank ≤ Fintype.card Q)
    {a b : I} (ab : a ≠ b) (full : (strip F a b).rank = Fintype.card Q) :
    2 ^ (Fintype.card I - 2) ≤ Fintype.card Q ^ 2 := by
  let H := strip F a b
  have unit : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp
    (mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr full))
  let P := H⁻¹
  have inv : P * strip F a b = 1 := nonsing_inv_mul H unit
  let S := (Finset.univ : Finset I) \ {a,b}
  have mem (i : ↥S) : i.val ≠ b ∧ a ≠ i.val := by
    have e := (Finset.mem_sdiff.mp i.property).2
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at e
    exact ⟨e.2,Ne.symm e.1⟩
  let L (i : ↥S) := P * strip F i.val b
  let X (i : ↥S) := P * strip F a i.val
  have diag (i : ↥S) : L i * X i - X i * L i = P := by
    unfold L X
    rw [h.pivot_identity cf cg ab P inv (mem i).1 (mem i).2,h.diag_strip,Matrix.mul_one]
  have other (i j : ↥S) (ne : i ≠ j) : L i * X j = X j * L i := by
    apply sub_eq_zero.mp
    unfold L X
    rw [h.pivot_identity cf cg ab P inv (mem i).1 (mem j).2,
      h.off_strip (show i.val ≠ j.val from fun e => ne (Subtype.ext e)),
      add_neg_cancel,Matrix.mul_zero]
  have low := word_count L X P H (mul_nonsing_inv H unit) diag other
  have count : Fintype.card ↥S = Fintype.card I - 2 := by
    rw [Fintype.card_coe,Finset.card_univ_sdiff]
    simp [ab]
  rw [count] at low
  exact low

theorem Joint.all_singular {F G : EndMat (I × Q) K} (h : Joint F G)
    (cf : F.rank ≤ Fintype.card Q) (cg : G.rank ≤ Fintype.card Q)
    (large : Fintype.card Q ^ 2 < 2 ^ (Fintype.card I - 2)) :
    ∀ i j, i ≠ j → (strip F i j).rank < Fintype.card Q := by
  intro i j ne
  exact lt_of_le_of_ne (rank_le_card_width _)
    (fun full => (not_le_of_gt large) (h.exponential cf cg ne full))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
