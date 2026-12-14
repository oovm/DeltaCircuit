import DeltaCircuitAlgebraicComplexity.ValiantBilateralWords
import DeltaCircuitAlgebraicComplexity.ValiantPairedCompression

/-! A right read can expose a left transition without reproducing the
transmitted projection. Only its restriction to the tested inputs matters. -/
noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Kronecker

variable {K V : Type} [Field K] [Fintype V] [DecidableEq V]

/-- Transferring just the selected inputs isolates one off-diagonal block. -/
theorem gate_response (P U R : EndMat V K) (H : Op V K)
    (tr : H * second R = first U * H) (uu : U*U = U) :
    first (1-U) * delta (first P) H * second R = first (gate P U) * H := by
  have dis : first (1-U) * first U = (0 : Op V K) := by
    rw [first, first, ← mul_kronecker_mul, Matrix.sub_mul, Matrix.one_mul, uu,
      sub_self, zero_kronecker]
  have hit : first (1-U) * first P * first U = first (gate P U) := by
    simp only [first, gate, ← mul_kronecker_mul, Matrix.one_mul]
  simp only [delta, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [tr, apart P R, ← Matrix.mul_assoc H, tr]
  simp only [← Matrix.mul_assoc, hit, dis, Matrix.zero_mul, sub_zero]

/-- The discrepancy is charged only on B*R. Neither a half-rank hypothesis
nor a rank approximation to the whole projection is needed. -/
theorem restricted_read (P U R B : EndMat V K) (H M : Op V K)
    (hm : H*M = 1) (tr : H * second R = first U * H) (uu : U*U = U) :
    (gate P U).rank * B.rank ≤ (delta (second B) (delta (first P) H)).rank +
      Fintype.card V * (B*R).rank := by
  let X := delta (first P) H
  let L := first (1-U)
  have eq : (gate P U ⊗ₖ B) * H =
      L * delta (second B) X * second R + L * X * second (B*R) := by
    have e : second (B*R) = second B * second R := by
      simp only [second, ← mul_kronecker_mul, Matrix.one_mul]
    have k : second B * first (gate P U) = gate P U ⊗ₖ B := by
      rw [second, first, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have g : L * X * second R = first (gate P U) * H := gate_response P U R H tr uu
    rw [delta, Matrix.mul_sub, Matrix.sub_mul, e, ← Matrix.mul_assoc (L*X),
      ← Matrix.mul_assoc L X, sub_add_cancel, ← Matrix.mul_assoc L,
      show L * second B = second B * L from apart _ _, Matrix.mul_assoc (second B),
      Matrix.mul_assoc (second B), g, ← Matrix.mul_assoc, k]
  have h := rank_mul_le_left ((gate P U ⊗ₖ B) * H) M
  rw [Matrix.mul_assoc, hm, Matrix.mul_one, rank_product, eq] at h
  have b := rank_mul_le_right (L * X) (second (B*R))
  rw [second, rank_product, rank_one] at b
  exact h.trans ((rank_plus _ _).trans (Nat.add_le_add
    ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)) b))

theorem bilateral_restricted (F G H Z M : Op V K) (total : F+G+H+Z = 1)
    (hm : H*M = 1) (U R : EndMat V K) (tr : H * second R = first U * H)
    (uu : U*U = U) {P B : EndMat V K} {a b : ℕ}
    (p : LegCost first F H P a) (r : LegCost second G H B b) :
    (gate P U).rank * B.rank ≤ 4*a*b*Z.rank + Fintype.card V * (B*R).rank := by
  have h := restricted_read P U R B H M hm tr uu
  rw [← delta_order _ _ _ (apart P B)] at h
  exact h.trans (Nat.add_le_add ((bilateral _ _ _ _ total p r).trans_eq (by ring)) le_rfl)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
