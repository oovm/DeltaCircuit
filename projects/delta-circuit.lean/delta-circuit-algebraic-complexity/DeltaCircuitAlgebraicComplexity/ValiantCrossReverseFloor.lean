import DeltaCircuitAlgebraicComplexity.ValiantCrossKernelPrice

/-! Measure the surviving address set rather than the residual widths after compression. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [Fintype I] [DecidableEq I]

def assemble (A : I → Matrix Q R K) (B : I → Matrix R Q K) : EndMat (I × Q) K :=
  Matrix.of fun x y => (A x.1 * B y.1) x.2 y.2

omit [DecidableEq Q] [DecidableEq I] in
theorem assemble_cap (A : I → Matrix Q R K) (B : I → Matrix R Q K) :
    (assemble A B).rank ≤ Fintype.card R := by
  let U : Matrix (I × Q) R K := Matrix.of fun x t => A x.1 x.2 t
  let V : Matrix R (I × Q) K := Matrix.of fun t y => B y.1 t y.2
  have eq : assemble A B = U * V := by
    apply Matrix.ext
    intro x y
    rfl
  rw [eq]
  exact (rank_mul_le_left U V).trans (rank_le_card_width U)

omit [Fintype I] in
theorem Scheme.joint_table (X : Scheme K I Q R S) :
    Joint (assemble X.A X.B) (assemble X.C X.D) := by
  intro i j x y
  change (X.A i * X.B j + X.C j * X.D i) x y = _
  by_cases ne : i = j
  · subst j
    rw [X.diag,Matrix.one_apply_eq,one_mul]
  · rw [X.off i j ne,Matrix.one_apply_ne ne,zero_mul]; rfl

theorem Scheme.reverse_floor (X : Scheme K I Q R S) (size : 3 ≤ Fintype.card Q) :
    4 * Fintype.card I ≤ 3 * (Fintype.card R + Fintype.card S) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card Q by simpa)
  have low := X.joint_table.flip.floor (i := e 0) (j := e 1) (k := e 2)
    (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
  have a := (rank_submatrix_le (assemble X.A X.B) (Prod.swap : Q × I → I × Q)
    (Prod.swap : Q × I → I × Q)).trans (assemble_cap _ _)
  have b := rank_submatrix_le (assemble X.C X.D)ᵀ (Prod.swap : Q × I → I × Q)
    (Prod.swap : Q × I → I × Q)
  rw [rank_transpose] at b
  exact low.trans (Nat.mul_le_mul_left _ (Nat.add_le_add a (b.trans (assemble_cap _ _))))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
