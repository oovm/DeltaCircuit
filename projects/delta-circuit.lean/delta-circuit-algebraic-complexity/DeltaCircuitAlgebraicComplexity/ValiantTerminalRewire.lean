import DeltaCircuitAlgebraicComplexity.ValiantTerminalCertificate

/-! Rewiring one side of the matching permutes rows but leaves a
left-versus-right flattening at full rank. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Terminal
open Matrix

variable {d : ℕ} {Q K : Type} [Field K]

def join (x y : Word Q d) : Assignment d Q :=
  fun p => if p.2 then y p.1 else x p.1

def flat (f : Table d Q K) : Matrix (Word Q d) (Word Q d) K :=
  Matrix.of fun x y => f (join x y)

def rewire (π : Equiv.Perm (Fin d)) (f : Table d Q K) : Table d Q K :=
  fun z => f (fun p => if p.2 then z p else z (π p.1, false))

def rows (Q : Type) (π : Equiv.Perm (Fin d)) : Equiv.Perm (Word Q d) where
  toFun x := fun i => x (π i)
  invFun x := fun i => x (π.symm i)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

omit [Field K] in
theorem flat_rewire (π : Equiv.Perm (Fin d)) (f : Table d Q K) :
    flat (rewire π f) = (flat f).submatrix (rows Q π) id := by
  ext x y
  change f _ = f _
  apply congrArg f
  funext p
  obtain ⟨i, b⟩ := p
  cases b <;> rfl

theorem flat_equality (d : ℕ) (Q K : Type) [Field K] [DecidableEq (Word Q d)] :
    flat (equality d Q K) = 1 := by
  classical
  ext x y
  rw [Matrix.one_apply]
  by_cases h : x = y
  · subst y
    simp [flat, equality, join]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    unfold flat
    rw [Matrix.of_apply, equality]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [join, hi])

theorem flat_rank [Fintype Q] (π : Equiv.Perm (Fin d)) (f : Table d Q K) :
    (flat (rewire π f)).rank = (flat f).rank := by
  rw [flat_rewire]
  apply Nat.le_antisymm
  · exact Matrix.rank_submatrix_le _ _ _
  · have back : flat f = ((flat f).submatrix (rows Q π) id).submatrix (rows Q π).symm id := by
      ext x y
      simp
    exact le_trans (le_of_eq (congrArg Matrix.rank back)) (Matrix.rank_submatrix_le _ _ _)

theorem rewire_rank (K Q : Type) [Field K] [Fintype Q] (π : Equiv.Perm (Fin d)) :
    (flat (rewire π (equality d Q K))).rank = Fintype.card Q ^ d := by
  classical
  rw [flat_rank, flat_equality, Matrix.rank_one]
  simp [Word]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Terminal
