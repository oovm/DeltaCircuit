import DeltaCircuitAlgebraicComplexity.ValiantCrossSampleResiduals

/-! Track samples exactly when removing a pivot column. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [Fintype I] [DecidableEq I] {u v h : ℕ}


/-- Deleting one column loses at most one dimension; if the column
is already zero, no dimension is lost. -/
theorem delete_sample_column (M : Matrix R I K) (a : I) :
    let N := M.submatrix id (Subtype.val : {i : I // i ≠ a} → I)
    M.rank ≤ N.rank + 1 ∧ (M.col a = 0 → M.rank ≤ N.rank) := by
  classical
  let J := {i : I // i ≠ a}
  let N := M.submatrix id (Subtype.val : J → I)
  let L : Matrix J I K := Matrix.of fun i j => if i.val = j then 1 else 0
  have e : N * L + vecMulVec (M.col a) (Pi.single a (1 : K)) = M := by
    apply Matrix.ext
    intro t j
    rw [Matrix.add_apply,Matrix.mul_apply,vecMulVec_apply]
    by_cases h : j = a
    · subst j
      have z : ∀ i : J, L i a = 0 := fun i => by simp [L,i.property]
      simp [z]
    · let b : J := ⟨j,h⟩
      rw [Finset.sum_eq_single b,Pi.single_eq_of_ne h,mul_zero,add_zero]
      · change M t j * (if j = j then 1 else 0) = M t j
        simp
      · intro i _ ne
        have d : i.val ≠ j := fun eq => ne (Subtype.ext eq)
        simp [L,d]
      · simp
  have b := rank_mul_le_left N L
  constructor
  · have f := rank_plus (N * L) (vecMulVec (M.col a) (Pi.single a (1 : K)))
    rw [e] at f
    exact f.trans (Nat.add_le_add b (rank_vecMulVec_le _ _))
  · intro z
    rw [z] at e
    have r : vecMulVec (0 : R → K) (Pi.single a (1 : K)) = 0 := by
      ext i j; simp
    rw [r,add_zero] at e
    rw [e] at b
    exact b

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
