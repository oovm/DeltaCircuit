import DeltaCircuitAlgebraicComplexity.ValiantCrossIndependentWords

/-! A single invertible mismatch couples every remaining address to the same pair of opposite strips. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype I]

/-- Read the block without any choice of rank factorization. -/
def strip (F : EndMat (I × Q) K) (i j : I) : EndMat Q K :=
  F.submatrix (Prod.mk i) (Prod.mk j)

/-- A full-rank block saturates the global budget. Its inverse transports
the entire row and column strips through one common intermediate space. -/
theorem strip_transport (F : EndMat (I × Q) K) (cap : F.rank ≤ Fintype.card Q)
    {a b : I} (P : EndMat Q K) (inv : P * strip F a b = 1) (i j : I) :
    strip F i b * P * strip F a j = strip F i j := by
  obtain ⟨A,B,_,_,e,_,_⟩ := split_rank F
  let U (x : I) := A.submatrix (Prod.mk x) id
  let V (x : I) := B.submatrix id (Prod.mk x)
  have f (x y : I) : U x * V y = strip F x y :=
    Matrix.ext fun l r => congrFun (congrFun e (x,l)) (y,r)
  have left : (P * U a) * V b = 1 := by rw [Matrix.mul_assoc,f,inv]
  have low := rank_mul_le_right (P * U a) (V b)
  rw [left,rank_one] at low
  have high := rank_le_card_height (V b)
  have sur : Function.Surjective (V b).mulVec :=
    mulVec_surjective_iff_rank_eq_card.mpr (by rw [Fintype.card_fin] at high ⊢; omega)
  have right : V b * (P * U a) = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro t
    obtain ⟨x,hx⟩ := sur (Pi.single t 1)
    rw [← hx,mulVec_mulVec,Matrix.mul_assoc,left,Matrix.mul_one,Matrix.one_mulVec]
  rw [← f,← f,← f,Matrix.mul_assoc (U i),Matrix.mul_assoc (U i),
    Matrix.mul_assoc (V b),← Matrix.mul_assoc P,← Matrix.mul_assoc (V b),right,Matrix.one_mul]

variable [DecidableEq I]

omit [Fintype I] [Fintype Q] in
theorem Joint.off_strip {F G : EndMat (I × Q) K} (h : Joint F G) {a b : I} (ne : a ≠ b) :
    strip G b a = -strip F a b := by
  apply Matrix.ext
  intro x y
  have e := h a b x y
  rw [one_apply_ne ne,zero_mul] at e
  exact eq_neg_of_add_eq_zero_right e

omit [Fintype I] [Fintype Q] in
theorem Joint.diag_strip {F G : EndMat (I × Q) K} (h : Joint F G) (a : I) :
    strip F a a + strip G a a = 1 := by
  apply Matrix.ext
  intro x y
  have e := h a a x y
  rw [one_apply_eq,one_mul] at e
  exact e

theorem Joint.pivot_identity {F G : EndMat (I × Q) K} (h : Joint F G)
    (cf : F.rank ≤ Fintype.card Q) (cg : G.rank ≤ Fintype.card Q)
    {a b : I} (ab : a ≠ b) (P : EndMat Q K) (inv : P * strip F a b = 1)
    {i j : I} (ib : i ≠ b) (aj : a ≠ j) :
    (P * strip F i b) * (P * strip F a j) - (P * strip F a j) * (P * strip F i b) =
      P * (strip F i j + strip G j i) := by
  have neg : -P * strip G b a = 1 := by rw [h.off_strip ab,neg_mul_neg,inv]
  have e := strip_transport G cg (-P) neg j i
  rw [h.off_strip aj,h.off_strip ib,neg_mul_neg,Matrix.mul_neg] at e
  have f := strip_transport F cf P inv i j
  rw [← e,← f,Matrix.mul_add,Matrix.mul_neg,sub_eq_add_neg]
  simp only [Matrix.mul_assoc]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
