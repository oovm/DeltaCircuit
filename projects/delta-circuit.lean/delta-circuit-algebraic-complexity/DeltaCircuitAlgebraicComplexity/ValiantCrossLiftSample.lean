import DeltaCircuitAlgebraicComplexity.ValiantCrossDeleteSample

/-! Return to the same input after restriction to the kernel of an address. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [Fintype I] [DecidableEq I] {u v h : ℕ}

namespace Scheme

/-- Preserve the sample on the entire kernel. The second one loses
no rank because its removed column is zero. -/
theorem lift_sample (X : Scheme K I Q R S) (a : I) (x : Q → K)
    (nz : x ≠ 0) (zero : X.D a *ᵥ x = 0) :
    ∃ (n u : ℕ) (Y : Scheme K {i : I // i ≠ a} (Fin n) (Fin u) S) (y : Fin n → K),
      n + (X.D a).rank = Fintype.card Q ∧ u + (X.A a).rank = Fintype.card R ∧
      y ≠ 0 ∧ (sample X.B x).rank ≤ (sample Y.B y).rank + 1 ∧
      (sample X.D x).rank = (sample Y.D y).rank := by
  obtain ⟨n,u,hn,hu,Y,H,lift⟩ := X.restrict_with_lift a
  obtain ⟨y,hy,b,d⟩ := lift x zero
  have l : H * sample Y.B y =
      (sample X.B x).submatrix id (Subtype.val : {i : I // i ≠ a} → I) := by
    exact Matrix.ext fun t j => (sample_mul H Y.B y t j).trans (congrFun (b j) t)
  have r : sample Y.D y =
      (sample X.D x).submatrix id (Subtype.val : {i : I // i ≠ a} → I) := by
    exact Matrix.ext fun t j => congrFun (d j) t
  refine ⟨n,u,Y,y,hn,hu,hy nz,?_,?_⟩
  · have h := (delete_sample_column (sample X.B x) a).1
    rw [← l] at h
    exact h.trans (Nat.add_le_add_right (rank_mul_le_right _ _) 1)
  · rw [r]
    exact le_antisymm ((delete_sample_column (sample X.D x) a).2 zero)
      (rank_submatrix_le _ _ _)

end Scheme

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
