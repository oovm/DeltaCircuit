import DeltaCircuitAlgebraicComplexity.ValiantCrossStackRank

/-! Recover a rank bound from a few unused addresses without assuming an invertible test. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S Z J : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [DecidableEq I] [Fintype Z] [Fintype J]

namespace Residue

theorem err_rank (X : Residue K I Q R S) (i t : I) : (X.err i t).rank ≤ X.slack :=
  (rank_plus _ _).trans (Nat.add_le_add ((rank_mul_le_left (X.P i) (X.T t)).trans
    (rank_le_card_width _)) ((rank_mul_le_right (X.U t) (X.V i)).trans (rank_le_card_height _)))

theorem diag_bound {H : Type} [Fintype H] (X : Residue K I Q R S)
    (M : Matrix H Q K) (i : I) :
    M.rank ≤ (M * X.L i * X.Y i).rank + (M * X.Y i).rank + X.slack := by
  have eq : M = M * X.L i * X.Y i + (M * X.Y i) * (-X.N i) + M * X.err i i := by
    have h := congrArg (fun D => M * D) (X.atom i i)
    simpa only [hit,if_true,Matrix.mul_one,Matrix.mul_add,Matrix.mul_sub,← Matrix.mul_assoc,
      Matrix.mul_neg,sub_eq_add_neg] using h
  calc
    M.rank = (M * X.L i * X.Y i + (M * X.Y i) * (-X.N i) + M * X.err i i).rank :=
      congrArg Matrix.rank eq
    _ ≤ _ := (rank_plus _ _).trans (Nat.add_le_add ((rank_plus _ _).trans
      (Nat.add_le_add_left (rank_mul_le_left _ _) _))
      ((rank_mul_le_right _ _).trans (X.err_rank i i)))

theorem off_bound {H : Type} [Fintype H] (X : Residue K I Q R S)
    (M : Matrix H Q K) {i j : I} (ne : i ≠ j) :
    (M * X.L i * X.Y j).rank ≤ (M * X.Y j).rank + X.slack := by
  have eq : M * X.L i * X.Y j = (M * X.Y j) * X.N i + (-M) * X.err i j := by
    have h := congrArg (fun D => M * D) (X.atom i j)
    simp only [hit,if_neg ne,Matrix.mul_zero,Matrix.mul_add,Matrix.mul_sub,← Matrix.mul_assoc] at h
    rw [Matrix.neg_mul]
    exact sub_eq_iff_eq_add'.mp (eq_neg_of_add_eq_zero_left h.symm)
  rw [eq]
  exact (rank_plus _ _).trans (Nat.add_le_add (rank_mul_le_left _ _)
    ((rank_mul_le_right _ _).trans (X.err_rank i j)))

/-- A matching test recovers the old rows. Every other test sees
at most twice the previous error plus the common complementary width. -/
theorem double_rows {H : Type} [Fintype H] (X : Residue K I Q R S)
    (M : Matrix H Q K) (i : I) :
    2 * M.rank ≤ (stack M (M * X.L i)).rank + 2 * (M * X.Y i).rank + X.slack := by
  have a := stack_min M (M * X.L i) (X.Y i)
  have b := X.diag_bound M i
  omega

theorem double_error {H : Type} [Fintype H] (X : Residue K I Q R S)
    (M : Matrix H Q K) {i j : I} (ne : i ≠ j) :
    (stack M (M * X.L i) * X.Y j).rank ≤ 2 * (M * X.Y j).rank + X.slack := by
  rw [stack_mul]
  exact (stack_max _ _).trans ((Nat.add_le_add_left (X.off_bound M ne) _).trans (by omega))

theorem one_probe {H : Type} [Fintype H] (X : Residue K I Q R S)
    (M : Matrix H Q K) (i : I) :
    2 * M.rank ≤ Fintype.card Q + 2 * (M * X.Y i).rank + X.slack := by
  exact (X.double_rows M i).trans (Nat.add_le_add_right
    (Nat.add_le_add_right (rank_le_card_width _) _) _)

theorem two_probes {H : Type} [Fintype H] (X : Residue K I Q R S)
    (M : Matrix H Q K) {i j : I} (ne : i ≠ j) :
    4 * M.rank ≤ Fintype.card Q + 4 * (M * X.Y i).rank + 4 * (M * X.Y j).rank +
      5 * X.slack := by
  have a := X.double_rows M i
  have b := X.one_probe (stack M (M * X.L i)) j
  have c := X.double_error M ne
  omega

theorem three_probes {H : Type} [Fintype H] (X : Residue K I Q R S)
    (M : Matrix H Q K) {i j k : I} {b : ℕ} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hi : (M * X.Y i).rank ≤ b) (hj : (M * X.Y j).rank ≤ b) (hk : (M * X.Y k).rank ≤ b) :
    8 * M.rank ≤ Fintype.card Q + 24 * b + 17 * X.slack := by
  have a := X.double_rows M i
  have h := X.two_probes (stack M (M * X.L i)) jk
  have c := X.double_error M ij
  have d := X.double_error M ik
  omega

end Residue

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
