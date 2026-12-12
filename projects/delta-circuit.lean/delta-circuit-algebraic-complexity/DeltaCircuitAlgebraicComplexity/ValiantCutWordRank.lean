import DeltaCircuitAlgebraicComplexity.ValiantCutExtension

/-! A basis-word sum factors through its label set. If each side
separately determines the label, the same rows and columns select
an identity matrix, including over fields of positive characteristic. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut
open Matrix

variable {I L R A K : Type} [Field K] (e : L ⊕ R ≃ I)

def left (w : Words I A) (a : A) (i : L) := w a (e (.inl i))
def right (w : Words I A) (a : A) (i : R) := w a (e (.inr i))

theorem row_col (w : Words I A) (a : A) (x : L → A) (y : R → A) :
    w a = join e x y ↔ left e w a = x ∧ right e w a = y := by
  rw [funext_iff, ← e.forall_congr_right]
  simp [left, right, join, Sum.forall, funext_iff]

variable [Fintype A]

open scoped Classical in
theorem word_matrix (K : Type) [Field K] (w : Words I A) :
    flat e (array K w) =
      (Matrix.of fun (x : L → A) a => if left e w a = x then (1 : K) else 0) *
      (Matrix.of fun a (y : R → A) => if right e w a = y then (1 : K) else 0) := by
  ext x y
  simp only [flat, Matrix.of_apply, array, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun a _ => by
    by_cases h : left e w a = x <;> simp [row_col, h]

variable [Fintype R] [DecidableEq R]

theorem word_le (K : Type) [Field K] (w : Words I A) :
    value e (array K w) ≤ Fintype.card A := by
  rw [value, word_matrix]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

theorem word_exact (K : Type) [Field K] (w : Words I A)
    (hl : Function.Injective (left e w)) (hr : Function.Injective (right e w)) :
    value e (array K w) = Fintype.card A := by
  classical
  have sub : (flat e (array K w)).submatrix (left e w) (right e w) = 1 := by
    ext a b
    simp only [Matrix.submatrix_apply, flat, Matrix.of_apply, array, row_col,
      hl.eq_iff, hr.eq_iff, Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro t _ ht
      simp [ht]
    · simp
  refine le_antisymm (word_le e K w) ?_
  have le := rank_submatrix_le (flat e (array K w)) (left e w) (right e w)
  rw [sub, rank_one] at le
  exact le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut
