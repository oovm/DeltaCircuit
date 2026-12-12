import DeltaCircuitAlgebraicComplexity.ValiantCutWordRank

/-! A side which receives a constant local word contributes at most
one dimension, including when the label sum vanishes in the field. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut
open Matrix

variable {I L R A K : Type} [Field K] (e : L ⊕ R ≃ I)
    [Fintype A] [Fintype R] [DecidableEq R]

theorem left_constant (K : Type) [Field K] (w : Words I A) (c : L → A)
    (h : ∀ a, left e w a = c) : value e (array K w) ≤ 1 := by
  classical
  rw [value, word_matrix]
  refine (rank_mul_le_left _ _).trans ?_
  let X : Matrix (L → A) Unit K := Matrix.of fun x _ => if c = x then 1 else 0
  let Y : Matrix Unit A K := Matrix.of fun _ _ => 1
  have eq : (Matrix.of fun (x : L → A) a =>
      if left e w a = x then (1 : K) else 0) = X * Y := by
    ext x a
    simp [X, Y, Matrix.mul_apply, h]
  have le : (X * Y).rank ≤ 1 :=
    (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq Fintype.card_unit)
  exact (congrArg Matrix.rank eq).le.trans le

theorem right_constant (K : Type) [Field K] (w : Words I A) (c : R → A)
    (h : ∀ a, right e w a = c) : value e (array K w) ≤ 1 := by
  classical
  rw [value, word_matrix]
  refine (rank_mul_le_right _ _).trans ?_
  let X : Matrix A Unit K := Matrix.of fun _ _ => 1
  let Y : Matrix Unit (R → A) K := Matrix.of fun _ y => if c = y then 1 else 0
  have eq : (Matrix.of fun a (y : R → A) =>
      @ite K (right e w a = y) (Classical.propDecidable _) 1 0) = X * Y := by
    ext a y
    simp [X, Y, Matrix.mul_apply, h]
  have le : (X * Y).rank ≤ 1 :=
    (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq Fintype.card_unit)
  exact (congrArg Matrix.rank eq).le.trans le

theorem share_ne (K : Type) [Field K] (a : A) {S : I → Prop} (h : ∃ i, S i) :
    array K (share a S) ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := h
  intro bad
  have v := congrFun bad (share a S a)
  unfold array at v
  rw [Finset.sum_eq_single a] at v
  · simp at v
  · intro b _ ne
    exact ite_eq_right (fun eq => ne (by simpa [share, hi] using congrFun eq i))
  · simp

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut
