import DeltaCircuitAlgebraicComplexity.ValiantSweepSamePairFormula

/-! At a common path the completed pair values form a matrix. A
nonzero entry identifies two entire normalized rows, even in positive
characteristic. Row cancellation is then incompatible with total one. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset
open scoped Classical

variable {J K : Type} [Field K] [Fintype J]

theorem coherent_sum_zero (v : J → K) (B : J → J → K)
    (diag : ∀ i, B i i = v i * v i) (zero : ∀ i, ∑ j, B i j = 0)
    (sym : ∀ i j, B i j = B j i)
    (triple : ∀ i j k, B i j * (B i k * (v i)⁻¹) = B j i * (B j k * (v j)⁻¹)) :
    ∑ i, v i = 0 := by
  let row := fun i k => B i k * (v i)⁻¹
  have same (i j) (nz : B i j ≠ 0) : row i = row j := by
    funext k
    apply mul_left_cancel₀ nz
    exact (triple i j k).trans (by rw [← sym i j])
  have self (j) : row j j = v j := by
    unfold row
    rw [diag]
    by_cases h : v j = 0
    · simp [h]
    rw [mul_assoc,mul_inv_cancel₀ h,mul_one]
  apply closed_sum univ (fun i j => row i = row j) v (fun _ _ => rfl)
    (fun _ _ _ _ _ _ hij hjk => hij.trans hjk)
  intro i _
  unfold nearby
  rw [sum_filter]
  calc
    _ = ∑ j, B i j * (v i)⁻¹ := by
      apply sum_congr rfl
      intro j _
      split
      next h => exact (self j).symm.trans (congrFun h.symm j)
      next h =>
        have z : B i j = 0 := Classical.byContradiction fun nz => h (same i j nz)
        rw [z,zero_mul]
    _ = 0 := by rw [← sum_mul,zero,zero_mul]

theorem coherence_failure (v : J → K) (B : J → J → K)
    (diag : ∀ i, B i i = v i * v i) (total : ∑ i, v i ≠ 0) :
    (∃ i, ∑ j, B i j ≠ 0) ∨ (∃ i j, B i j ≠ B j i) ∨
      ∃ i j k, B i j * (B i k * (v i)⁻¹) ≠ B j i * (B j k * (v j)⁻¹) := by
  by_contra! h
  exact total (coherent_sum_zero v B diag h.1 h.2.1 h.2.2)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
