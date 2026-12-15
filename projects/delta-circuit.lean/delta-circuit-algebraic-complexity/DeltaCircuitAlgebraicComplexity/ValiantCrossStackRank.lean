import DeltaCircuitAlgebraicComplexity.ValiantCrossCubeRootGap

/-! Count new row directions by testing both observations on a common subspace. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K Q H : Type} [Field K] [Fintype Q] [Fintype H]

namespace Residue

/-- Two observations of the same input, with separately addressable outputs. -/
def stack (A B : Matrix H Q K) : Matrix (H ⊕ H) Q K :=
  Matrix.of (Sum.elim A B)

omit [Fintype H] in
theorem stack_mul (A B : Matrix H Q K) (Y : EndMat Q K) :
    stack A B * Y = stack (A * Y) (B * Y) := by
  apply Matrix.ext
  rintro (i|i) j <;> rfl

theorem stack_max (A B : Matrix H Q K) : (stack A B).rank ≤ A.rank + B.rank := by
  classical
  let E : Matrix (H ⊕ H) H K := Matrix.of (Sum.elim (1 : EndMat H K) 0)
  let F : Matrix (H ⊕ H) H K := Matrix.of (Sum.elim 0 (1 : EndMat H K))
  have eq : stack A B = E * A + F * B := by
    apply Matrix.ext
    rintro (i|i) j
    · change A i j = ((1 : EndMat H K) * A + (0 : EndMat H K) * B) i j
      rw [Matrix.one_mul,Matrix.zero_mul,add_zero]
    · change B i j = ((0 : EndMat H K) * A + (1 : EndMat H K) * B) i j
      rw [Matrix.zero_mul,Matrix.one_mul,zero_add]
  rw [eq]
  exact (rank_plus _ _).trans (Nat.add_le_add (rank_mul_le_right _ _) (rank_mul_le_right _ _))

/-- Count the part of the second observation which survives a test
that nearly annihilates the first. The overlap costs at most rank (A Y). -/
theorem stack_min (A B : Matrix H Q K) (Y : EndMat Q K) :
    A.rank + (B * Y).rank ≤ (stack A B).rank + (A * Y).rank := by
  obtain ⟨U,V,_,_,h,_,_⟩ := split_rank (stack A B)
  let L := U.submatrix Sum.inl id
  let N := U.submatrix Sum.inr id
  have a : L * V = A := Matrix.ext fun i j => congrFun (congrFun h (.inl i)) j
  have b : N * V = B := Matrix.ext fun i j => congrFun (congrFun h (.inr i)) j
  have low := rank_mul_ge L (V * Y)
  rw [← Matrix.mul_assoc,a,Fintype.card_fin] at low
  have l := rank_mul_le_left L V
  have r := rank_mul_le_right N (V * Y)
  rw [a] at l
  rw [← Matrix.mul_assoc,b] at r
  omega

end Residue

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
