import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Split a rectangular matrix through its image. Explicit one-sided
inverses certify both bounds, also when the image has dimension zero. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Matrix

variable {K M N R : Type} [Field K] [Fintype M] [Fintype N]

theorem split_rank (X : Matrix M N K) :
    ∃ (A : Matrix M (Fin X.rank) K) (B : Matrix (Fin X.rank) N K)
      (L : Matrix (Fin X.rank) M K) (D : Matrix N (Fin X.rank) K),
      A * B = X ∧ L * A = 1 ∧ B * D = 1 := by
  classical
  let f := Matrix.toLin' X
  let e : LinearMap.range f ≃ₗ[K] (Fin X.rank → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_pi, Fintype.card_fin]; rfl)
  let a := (LinearMap.range f).subtype.comp e.symm.toLinearMap
  let b := e.toLinearMap.comp f.rangeRestrict
  have ab : a.comp b = f := by
    ext x i
    simp [a, b]
  have inj : Function.Injective a :=
    (LinearMap.range f).subtype_injective.comp e.symm.injective
  have sur : Function.Surjective b := by
    intro y
    obtain ⟨x, hx⟩ := (e.symm y).property
    have eq : f.rangeRestrict x = e.symm y := Subtype.ext hx
    exact ⟨x, by simp [b, eq]⟩
  obtain ⟨l, hl⟩ := a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  obtain ⟨r, hr⟩ := b.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  refine ⟨LinearMap.toMatrix' a, LinearMap.toMatrix' b,
    LinearMap.toMatrix' l, LinearMap.toMatrix' r, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ab]
    exact LinearMap.toMatrix'_toLin' X
  · rw [← LinearMap.toMatrix'_comp, hl, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, hr, LinearMap.toMatrix'_id]

theorem rank_of_split [Fintype R] [DecidableEq R]
    (A : Matrix M R K) (B : Matrix R N K) (L : Matrix R M K) (D : Matrix N R K)
    (left : L * A = 1) (right : B * D = 1) : (A * B).rank = Fintype.card R := by
  refine le_antisymm ((rank_mul_le_left A B).trans (rank_le_card_width A)) ?_
  have back : L * (A * B) * D = 1 := by rw [← Matrix.mul_assoc, left, Matrix.one_mul, right]
  exact (rank_one (R := K) (n := R)).symm.le.trans
    ((congrArg Matrix.rank back.symm).le.trans
      ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
