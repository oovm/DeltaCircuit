import DeltaCircuitAlgebraicComplexity.ValiantCrossPivotBound

/-! Change the pivot address and compensate on the paired indices without changing any target entries. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K R S Q : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] {m : ℕ}

namespace Scheme

def shear (X : Scheme K (Fin (m+1)) Q R S) (t : Fin m → K) :
    Scheme K (Fin (m+1)) Q R S := by
  let A := X.A 0 + ∑ i, t i • X.A i.succ
  let D := X.D 0 + ∑ i, t i • X.D i.succ
  let B (j : Fin m) := X.B j.succ - t j • X.B 0
  let C (j : Fin m) := X.C j.succ - t j • X.C 0
  have expand (j : Fin (m+1)) :
      A * X.B j + X.C j * D = X.A 0 * X.B j + X.C j * X.D 0 +
      ∑ i, t i • (X.A i.succ * X.B j + X.C j * X.D i.succ) := by
    simp only [A,D,Matrix.add_mul,Matrix.mul_add,Matrix.sum_mul,Matrix.mul_sum,
      Matrix.smul_mul,Matrix.mul_smul,smul_add,Finset.sum_add_distrib]
    ac_rfl
  have first : A * X.B 0 + X.C 0 * D = 1 := by
    rw [expand,X.diag]
    simp [X.off _ _ (Fin.succ_ne_zero _)]
  have rest (j : Fin m) : A * B j + C j * D = 0 := by
    have h : A * X.B j.succ + X.C j.succ * D = t j • (1 : EndMat Q K) := by
      rw [expand,X.off _ _ (Fin.succ_ne_zero _).symm,zero_add,Finset.sum_eq_single j]
      · rw [X.diag]
      · intro i _ ne
        rw [X.off _ _ (mt Fin.succ_inj.mp ne),smul_zero]
      · simp
    simp only [B,C,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      sub_add_sub_comm,← smul_add,first,h,sub_self]
  have tail (i j : Fin m) :
      X.A i.succ * B j + C j * X.D i.succ =
        X.A i.succ * X.B j.succ + X.C j.succ * X.D i.succ := by
    simp only [B,C,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      sub_add_sub_comm,← smul_add,X.off _ _ (Fin.succ_ne_zero i),smul_zero,sub_zero]
  refine ⟨Fin.cases A (fun i => X.A i.succ),Fin.cases (X.B 0) B,
    Fin.cases (X.C 0) C,Fin.cases D (fun i => X.D i.succ),?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact first
    | succ i => exact (tail i i).trans (X.diag _)
  · intro i j ne
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (ne rfl).elim
      | succ j => exact rest j
    | succ i =>
      cases j using Fin.cases with
      | zero => exact X.off _ _ ne
      | succ j => exact (tail i j).trans (X.off _ _ ne)

theorem choose_pivot [Infinite K] (X : Scheme K (Fin (m+1)) Q R S) :
    ∃ Y : Scheme K (Fin (m+1)) Q R S,
      Sends (Y.D 0) (fun j : Fin m => Y.D j.succ) := by
  obtain ⟨t,_,h⟩ := paired_pivot (X.A 0)ᵀ (X.D 0)
    (fun j : Fin m => (X.A j.succ)ᵀ) (fun j => X.D j.succ)
  exact ⟨X.shear t,h⟩

end Scheme

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
