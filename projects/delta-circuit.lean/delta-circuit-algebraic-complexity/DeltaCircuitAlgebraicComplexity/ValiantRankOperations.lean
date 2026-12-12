import DeltaCircuitAlgebraicComplexity.ValiantRankSplit

/-! The same split witnesses compute rank under both operations,
without assumptions on the characteristic or nonzero ranks. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Matrix
open scoped Kronecker

variable {K M N P Q : Type} [Field K]
  [Fintype M] [Fintype N] [Fintype P] [Fintype Q]

theorem rank_product (X : Matrix M N K) (Y : Matrix P Q K) :
    (X ⊗ₖ Y).rank = X.rank * Y.rank := by
  obtain ⟨A, B, L, D, ab, la, bd⟩ := split_rank X
  obtain ⟨A', B', L', D', ab', la', bd'⟩ := split_rank Y
  have h := rank_of_split (A ⊗ₖ A') (B ⊗ₖ B') (L ⊗ₖ L') (D ⊗ₖ D')
    (by rw [← mul_kronecker_mul, la, la', one_kronecker_one])
    (by rw [← mul_kronecker_mul, bd, bd', one_kronecker_one])
  rw [← mul_kronecker_mul, ab, ab', Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at h
  exact h

theorem rank_blocks (X : Matrix M N K) (Y : Matrix P Q K) :
    (fromBlocks X 0 0 Y).rank = X.rank + Y.rank := by
  obtain ⟨A, B, L, D, ab, la, bd⟩ := split_rank X
  obtain ⟨A', B', L', D', ab', la', bd'⟩ := split_rank Y
  have h := rank_of_split (fromBlocks A 0 0 A') (fromBlocks B 0 0 B')
    (fromBlocks L 0 0 L') (fromBlocks D 0 0 D')
    (by simp [fromBlocks_multiply, la, la', fromBlocks_one])
    (by simp [fromBlocks_multiply, bd, bd', fromBlocks_one])
  simpa [fromBlocks_multiply, ab, ab'] using h

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
