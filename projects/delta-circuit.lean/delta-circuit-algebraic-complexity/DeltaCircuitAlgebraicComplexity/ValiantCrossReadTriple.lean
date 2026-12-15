import DeltaCircuitAlgebraicComplexity.ValiantCrossReadPair

/-! Peel a test through three letters without multiplying the error by the number of tuples. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S Z J : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [DecidableEq I] [Fintype Z] [Fintype J]

namespace Residue

def word (L : I → EndMat Q K) (a b c : I) := L a * L b * L c

def response (X : Residue K I Q R S) (t a b c : I) :=
  hit K Q a t * (X.N b * X.N c) + X.L a * hit K Q b t * X.N c +
    X.L a * X.L b * hit K Q c t

def loss (X : Residue K I Q R S) (t a b c : I) :=
  X.err a t * (X.N b * X.N c) + X.L a * X.err b t * X.N c +
    X.L a * X.L b * X.err c t

theorem telescope (X : Residue K I Q R S) (t a b c : I) :
    X.response t a b c = word X.L a b c * X.Y t - X.Y t * word X.N a b c +
      X.loss t a b c := by
  unfold response word loss
  rw [X.atom,X.atom,X.atom]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
  abel

/-- The same coefficient array is used in both products. Neither
the weights nor the maps from the common index set need be injective. -/
theorem triple (X : Residue K I Q R S) (w : Z → K) (a b c : J → I)
    (i j k : Z → J) (t : I) :
    (∑ z, w z • X.response t (a (i z)) (b (j z)) (c (k z))).rank ≤
    (∑ z, w z • word X.L (a (i z)) (b (j z)) (c (k z))).rank +
    (∑ z, w z • word X.N (a (i z)) (b (j z)) (c (k z))).rank +
      3 * (Fintype.card J * X.slack) := by
  refine (read_cap w (fun z => word X.L (a (i z)) (b (j z)) (c (k z)))
    (fun z => word X.N (a (i z)) (b (j z)) (c (k z))) _
    (fun z => X.loss t (a (i z)) (b (j z)) (c (k z))) (X.Y t)
    (fun z => X.telescope t _ _ _)).trans (Nat.add_le_add_left ?_ _)
  simp only [loss,smul_add,Finset.sum_add_distrib]
  have u := X.front w a i (fun z => X.N (b (j z)) * X.N (c (k z))) t
  have v := X.middle w a c i k (fun z => b (j z)) t
  have r := X.back w c k (fun z => X.L (a (i z)) * X.L (b (j z))) t
  exact (rank_plus _ _).trans ((Nat.add_le_add ((rank_plus _ _).trans
    (Nat.add_le_add u v)) r).trans (by omega))

end Residue

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
