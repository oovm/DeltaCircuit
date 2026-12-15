import DeltaCircuitAlgebraicComplexity.ValiantCrossBundles

/-! For a three-letter word even the middle error pays only for one outer address at a time. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S Z J : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [DecidableEq I] [Fintype Z] [Fintype J]

namespace Residue

def err (X : Residue K I Q R S) (i t : I) := X.P i * X.T t + X.U t * X.V i

def slack (_X : Residue K I Q R S) := Fintype.card R + Fintype.card S

theorem front (X : Residue K I Q R S) (w : Z → K) (a : J → I) (i : Z → J)
    (B : Z → EndMat Q K) (t : I) :
    (∑ z, w z • (X.err (a (i z)) t * B z)).rank ≤ Fintype.card J * X.slack := by
  have l := bundle w i (fun j => X.P (a j)) (fun z => X.T t * B z)
  have r := bundle w i (fun _ => X.U t) (fun z => X.V (a (i z)) * B z)
  simp only [err,Matrix.add_mul,Matrix.mul_assoc,smul_add,Finset.sum_add_distrib,slack,Nat.mul_add]
  exact (rank_plus _ _).trans (Nat.add_le_add l r)

theorem back (X : Residue K I Q R S) (w : Z → K) (a : J → I) (i : Z → J)
    (B : Z → EndMat Q K) (t : I) :
    (∑ z, w z • (B z * X.err (a (i z)) t)).rank ≤ Fintype.card J * X.slack := by
  have l := bundle_right w i (fun z => B z * X.P (a (i z))) (fun _ => X.T t)
  have r := bundle_right w i (fun z => B z * X.U t) (fun j => X.V (a j))
  simp only [err,Matrix.mul_add,← Matrix.mul_assoc,smul_add,Finset.sum_add_distrib,slack,Nat.mul_add]
  exact (rank_plus _ _).trans (Nat.add_le_add l r)

theorem middle (X : Residue K I Q R S) (w : Z → K) (a b : J → I)
    (i k : Z → J) (j : Z → I) (t : I) :
    (∑ z, w z • (X.L (a (i z)) * X.err (j z) t * X.N (b (k z)))).rank ≤
      Fintype.card J * X.slack := by
  have h := price_pair w i k (fun x => X.L (a x) * X.U t) (fun z => X.V (j z) * X.N (b (k z)))
    (fun z => X.L (a (i z)) * X.P (j z)) (fun x => X.T t * X.N (b x))
  simpa only [err,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc,slack,add_comm] using h

theorem single (X : Residue K I Q R S) (w : Z → K) (a : J → I) (i : Z → J) (t : I) :
    (∑ z, w z • X.err (a (i z)) t).rank ≤ Fintype.card J * X.slack := by
  simpa only [Matrix.mul_one] using X.front w a i (fun _ => 1) t

end Residue

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
