import DeltaCircuitAlgebraicComplexity.ValiantCrossSharedResiduals

/-! Decode one address from arbitrary weighted one- and two-letter words. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S Z J : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [DecidableEq I] [Fintype Z] [Fintype J]

namespace Residue

theorem read_cap (w : Z → K) (A B D E : Z → EndMat Q K) (Y : EndMat Q K)
    (h : ∀ z, D z = A z * Y - Y * B z + E z) :
    (∑ z, w z • D z).rank ≤ (∑ z, w z • A z).rank +
      (∑ z, w z • B z).rank + (∑ z, w z • E z).rank := by
  classical
  have eq : ∑ z, w z • D z =
      (∑ z, w z • A z) * Y + -(Y * (∑ z, w z • B z)) + ∑ z, w z • E z := by
    simp only [h,smul_add,smul_neg,Finset.sum_add_distrib,Finset.sum_neg_distrib,
      Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,sub_eq_add_neg]
  rw [eq]
  exact (rank_plus _ _).trans (Nat.add_le_add_right
    ((rank_plus _ _).trans (Nat.add_le_add (rank_mul_le_left _ _)
      ((minus_rank _).trans (rank_mul_le_right _ _)))) _)

def hit (K Q : Type) [Field K] [Fintype Q] [DecidableEq Q] (i t : I) : EndMat Q K :=
  if i = t then 1 else 0

theorem atom (X : Residue K I Q R S) (i t : I) :
    hit K Q i t = X.L i * X.Y t - X.Y t * X.N i + X.err i t := (X.read i t).symm

theorem letter (X : Residue K I Q R S) (w : J → K) (a : J → I) (t : I) :
    (∑ j, w j • hit K Q (a j) t).rank ≤
      (∑ j, w j • X.L (a j)).rank + (∑ j, w j • X.N (a j)).rank +
        Fintype.card J * X.slack :=
  (read_cap w (fun j => X.L (a j)) (fun j => X.N (a j))
    (fun j => hit K Q (a j) t) (fun j => X.err (a j) t) (X.Y t) (fun j => X.atom (a j) t)).trans
    (Nat.add_le_add_left (X.single w a id t) _)

theorem pair (X : Residue K I Q R S) (w : Z → K) (a b : J → I) (i j : Z → J) (t : I) :
    (∑ z, w z • (hit K Q (a (i z)) t * X.N (b (j z)) +
      X.L (a (i z)) * hit K Q (b (j z)) t)).rank ≤
    (∑ z, w z • (X.L (a (i z)) * X.L (b (j z)))).rank +
    (∑ z, w z • (X.N (a (i z)) * X.N (b (j z)))).rank +
      2 * (Fintype.card J * X.slack) := by
  let E (z : Z) := X.err (a (i z)) t * X.N (b (j z)) + X.L (a (i z)) * X.err (b (j z)) t
  refine (read_cap w (fun z => X.L (a (i z)) * X.L (b (j z)))
    (fun z => X.N (a (i z)) * X.N (b (j z))) _ E (X.Y t) ?_).trans
    (Nat.add_le_add_left ?_ _)
  · intro z
    rw [X.atom,X.atom]
    simp only [E,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
    abel
  · simp only [E,smul_add,Finset.sum_add_distrib,two_mul]
    exact (rank_plus _ _).trans (Nat.add_le_add
      (X.front w a i (fun z => X.N (b (j z))) t) (X.back w b j (fun z => X.L (a (i z))) t))

end Residue

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
