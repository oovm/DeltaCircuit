import DeltaCircuitAlgebraicComplexity.ValiantCrossBothSides

/-! Exchange the address spaces without changing the two intermediate spaces. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [Fintype I] [DecidableEq I] {u v h : ℕ}

namespace Scheme

/-- Exchange the two address spaces before any rank factorization.
The first strip and the last strip are the two original samples. -/
def rotate (X : Scheme K I Q R S) : Scheme K Q I R S where
  A y := Matrix.of fun j r => X.B j r y
  B x := Matrix.of fun r i => X.A i x r
  C x := Matrix.of fun j s => X.C j x s
  D y := Matrix.of fun s i => X.D i s y
  diag y := by
    apply Matrix.ext
    intro j i
    change (∑ r, X.B j r y * X.A i y r) + (∑ s, X.C j y s * X.D i s y) =
      (1 : EndMat I K) j i
    simp_rw [mul_comm (X.B j _ y)]
    change (X.A i * X.B j + X.C j * X.D i) y y = _
    by_cases h : i = j
    · subst j; rw [X.diag,one_apply_eq,one_apply_eq]
    · rw [X.off i j h,Matrix.zero_apply,one_apply_ne (Ne.symm h)]
  off y x ne := by
    apply Matrix.ext
    intro j i
    change (∑ r, X.B j r y * X.A i x r) + (∑ s, X.C j x s * X.D i s y) = 0
    simp_rw [mul_comm (X.B j _ y)]
    change (X.A i * X.B j + X.C j * X.D i) x y = _
    by_cases h : i = j
    · subst j; rw [X.diag,one_apply_ne ne.symm]
    · rw [X.off i j h,Matrix.zero_apply]

/-- Place a given nonzero input on the exchanged side. Both ranks
refer to exactly the same input of the original implementation. -/
theorem sample_pair (X : Scheme K I Q R S) (x : Q → K) (nz : x ≠ 0) :
    ∃ (Y : Scheme K Q I R S) (a : Q),
      Y.A a = (sample X.B x)ᵀ ∧ Y.D a = sample X.D x := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp nz
  obtain ⟨Y,l,r⟩ := X.rotate.place_pair x a ha
  refine ⟨Y,a,?_,?_⟩
  · rw [l]
    apply Matrix.ext
    intro j t
    rw [Matrix.sum_apply]
    change (∑ i, x i * X.B j t i) = ∑ i, X.B j t i * x i
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · rw [r]
    apply Matrix.ext
    intro t j
    rw [Matrix.sum_apply]
    change (∑ i, x i * X.D j t i) = ∑ i, X.D j t i * x i
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Scheme

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
