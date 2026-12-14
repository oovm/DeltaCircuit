import DeltaCircuitAlgebraicComplexity.ValiantGridObservation
import DeltaCircuitAlgebraicComplexity.ValiantRankOperations

/-! Restrict a single residual before testing the other direction of a crossing.
The tests may overlap; only the reconstructed output has to be lossless. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Kronecker

variable {K Q I : Type} [Field K] [Fintype Q] [DecidableEq Q] [Fintype I]

abbrev EndMat (Q K : Type) := Matrix Q Q K
abbrev Op (Q K : Type) := Matrix (Q × Q) (Q × Q) K

def read (P U : EndMat Q K) (M : Op Q K) : Op Q K :=
  (P ⊗ₖ (1 : EndMat Q K)) * M * ((1 : EndMat Q K) ⊗ₖ U)

theorem rank_read (P U : EndMat Q K) (M : Op Q K) :
    (read P U M).rank ≤ M.rank :=
  (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem read_add (P U : EndMat Q K) (M N : Op Q K) :
    read P U (M + N) = read P U M + read P U N := by
  simp only [read, Matrix.mul_add, Matrix.add_mul]

/-- The second test acts on the two factors left untouched by the first. -/
theorem crossed (P U R D : EndMat Q K) (G Z : Op Q K)
    (eq : G + Z = 1)
    (zero : ((1 : EndMat Q K) ⊗ₖ R) * G * (D ⊗ₖ (1 : EndMat Q K)) = 0) :
    (P * D).rank * (R * U).rank ≤ (read P U Z).rank := by
  let L := (1 : EndMat Q K) ⊗ₖ R
  let T := D ⊗ₖ (1 : EndMat Q K)
  have a : L * (P ⊗ₖ (1 : EndMat Q K)) = (P ⊗ₖ (1 : EndMat Q K)) * L := by
    simp only [L, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have b : ((1 : EndMat Q K) ⊗ₖ U) * T = T * ((1 : EndMat Q K) ⊗ₖ U) := by
    simp only [T, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have kill : L * read P U G * T = 0 := by
    unfold read
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a, Matrix.mul_assoc _ L G,
      Matrix.mul_assoc, b, ← Matrix.mul_assoc, Matrix.mul_assoc _ (L*G) T,
      show L * G * T = 0 from zero, Matrix.mul_zero, Matrix.zero_mul]
  have e := congrArg (fun M => L * read P U M * T) eq
  simp only [read_add, Matrix.mul_add, Matrix.add_mul, kill, zero_add] at e
  have val : L * read P U 1 * T = (P*D) ⊗ₖ (R*U) := by
    simp only [L, T, read, Matrix.mul_one, ← mul_kronecker_mul, Matrix.one_mul]
  rw [val] at e
  rw [← rank_product, ← e]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem retain (P D : EndMat Q K) {a d : ℕ} (cap : (1-D).rank ≤ d)
    (size : a + d ≤ P.rank) : a ≤ (P*D).rank := by
  have h := rank_plus (P*D) (P*(1-D))
  have l := (rank_mul_le_right P (1-D)).trans cap
  rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one] at h
  omega

/-- An injective family of output reads suffices, even with nonuniform batches. -/
theorem batches (P U : EndMat Q K) (R D : I → EndMat Q K) (G Z : Op Q K)
    (eq : G + Z = 1) (a : ℕ) (size : ∀ i, a + (1-D i).rank ≤ P.rank)
    (cover : U.rank ≤ ∑ i, (R i * U).rank)
    (kill : ∀ i, ((1 : EndMat Q K) ⊗ₖ R i) * G * (D i ⊗ₖ (1 : EndMat Q K)) = 0) :
    a * U.rank ≤ Fintype.card I * (read P U Z).rank := by
  refine (Nat.mul_le_mul_left a cover).trans ?_
  rw [Finset.mul_sum]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (Nat.mul_le_mul_right _ (retain P (D i) le_rfl (size i))).trans
      (crossed P U (R i) (D i) G Z eq (kill i)))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
