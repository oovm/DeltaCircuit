import DeltaCircuitAlgebraicComplexity.ValiantGridCompleteWeights

/-! Eliminate a low-dimensional family of slices without losing the identity
on a second wire. Linear combinations on one side of a cut do not raise rank. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Matrix
variable {K Q R : Type} [Field K] [Fintype Q] [Fintype R]

theorem slice_kernel (M : Matrix Q R K) (lt : M.rank < Fintype.card Q) :
    ∃ (v : Q → K) (b : Q), v b = 1 ∧ ∀ r, ∑ a, v a * M a r = 0 := by
  have bad : ¬Function.Injective M.transpose.mulVecLin := by
    intro h
    have eq : M.transpose.rank = Fintype.card Q := by
      rw [Matrix.rank,LinearMap.finrank_range_of_inj h,Module.finrank_pi]
    rw [rank_transpose] at eq
    exact lt.ne eq
  rw [Function.Injective] at bad
  push Not at bad
  obtain ⟨x,y,eq,ne⟩ := bad
  obtain ⟨b,nb⟩ := Function.ne_iff.mp ne
  have nz := sub_ne_zero.mpr nb
  have zero : M.transpose *ᵥ (x-y) = 0 := by
    rw [← mulVecLin_apply,map_sub,eq,sub_self]
  refine ⟨fun a => (x b - y b)⁻¹ * (x a - y a),b,inv_mul_cancel₀ nz,?_⟩
  intro r
  have row : ∑ a, M a r * (x a - y a) = 0 := congrFun zero r
  simp_rw [mul_assoc,mul_comm (x _ - y _)]
  rw [← Finset.mul_sum,row,mul_zero]

theorem combine_rows (M : Matrix (Q × R) R K) (v : Q → K) :
    (Matrix.of fun x y => ∑ a, v a * M (a,x) y).rank ≤ M.rank := by
  classical
  let P : Matrix R (Q × R) K := Matrix.of fun x p => if x = p.2 then v p.1 else 0
  have eq : (Matrix.of fun x y => ∑ a, v a * M (a,x) y) = P * M := by
    ext x y
    simp [P,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul]
  rw [eq]
  exact rank_mul_le_right _ _

theorem combine_cols (M : Matrix R (Q × R) K) (v : Q → K) :
    (Matrix.of fun x y => ∑ a, v a * M x (a,y)).rank ≤ M.rank := by
  have eq : (Matrix.of fun x y => ∑ a, v a * M x (a,y)) =
      (Matrix.of fun y x => ∑ a, v a * M.transpose (a,y) x).transpose := rfl
  rw [eq,rank_transpose]
  exact (combine_rows _ v).trans_eq (rank_transpose _)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
