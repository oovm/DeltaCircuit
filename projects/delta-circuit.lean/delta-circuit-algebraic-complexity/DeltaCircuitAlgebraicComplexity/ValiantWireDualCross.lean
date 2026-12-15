import DeltaCircuitAlgebraicComplexity.ValiantWireDualProduct
import DeltaCircuitAlgebraicComplexity.ValiantRankOperations

/-! Two halves are paired crosswise. The original cut sees an outer
product, while the row/column cut sees a Kronecker product. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open Matrix
open scoped Classical Kronecker

variable {K X D : Type} [Field K] [Fintype X] [Fintype D]

def cross (M N : Matrix X X K) (x₀ x₁ y₀ y₁ : X) := M x₀ y₁ * N x₁ y₀

def native (M N : Matrix X X K) : Matrix (X × X) (X × X) K :=
  Matrix.of fun a b => cross M N a.1 b.1 b.2 a.2

def rows (M N : Matrix X X K) : Matrix (X × X) (X × X) K :=
  Matrix.of fun x y => cross M N x.1 x.2 y.2 y.1

theorem native_le (M N : Matrix X X K) : (native M N).rank ≤ 1 := by
  exact (Separated.single (fun a : X × X => M a.1 a.2)
    (fun b : X × X => N b.1 b.2)).rank_le

theorem rows_rank (M N : Matrix X X K) :
    (rows M N).rank = M.rank * N.rank :=
  Chain.Network.rank_product M N

omit [Fintype X] in
/-- Any choice of the two matrices fails somewhere on the full target.
The two constant diagonal tests force a nonzero off-diagonal entry. -/
theorem not_target [Nontrivial X] (M N : Matrix X X K) :
    ¬ ∀ x₀ x₁ y₀ y₁, cross M N x₀ x₁ y₀ y₁ =
      if x₀ = y₀ ∧ x₁ = y₁ then 1 else 0 := by
  intro eq
  obtain ⟨x,y,ne⟩ := exists_pair_ne X
  have a : M x x * N x x = 1 := by simpa [cross] using eq x x x x
  have b : M y y * N y y = 1 := by simpa [cross] using eq y y y y
  have c : M x x * N y y = 0 := by simpa [cross,ne] using eq x y y x
  rcases mul_eq_zero.mp c with h|h
  · simp [h] at a
  · simp [h] at b

theorem hard_cross (K D : Type) [Field K] [Fintype K] [Fintype D] (n w t : ℕ)
    (gap : 2 * (w*n*Fintype.card D) + (n^Fintype.card D + n^Fintype.card D)*t <
      n^Fintype.card D * n^Fintype.card D) :
    ∃ M : Matrix (Words D w) (Words D w) K, (native M M).rank ≤ 1 ∧
      ∀ A B C H : D → Matrix (Fin n) (Fin w) K, Onto A → Onto B → Onto C → Onto H →
        (t+1)^2 ≤ (rows (sample A B M) (sample C H M)).rank := by
  obtain ⟨M,high⟩ := hard_matrix K D n w t gap
  refine ⟨M,native_le _ _,fun A B C H a b c h => ?_⟩
  rw [rows_rank,sq]
  exact Nat.mul_le_mul (high A B a b) (high C H c h)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
