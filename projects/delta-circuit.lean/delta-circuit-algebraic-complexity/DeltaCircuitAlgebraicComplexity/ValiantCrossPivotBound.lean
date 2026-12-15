import DeltaCircuitAlgebraicComplexity.ValiantCrossKernelCoordinates

/-! Budget each individual pivot using all three addresses in both orientations. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I R S Q : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S]

structure Scheme (K I Q R S : Type) [Field K] [Fintype Q] [DecidableEq Q]
    [Fintype R] [Fintype S] where
  A : I → Matrix Q R K
  B : I → Matrix R Q K
  C : I → Matrix Q S K
  D : I → Matrix S Q K
  diag : ∀ i, A i * B i + C i * D i = 1
  off : ∀ i j, i ≠ j → A i * B j + C j * D i = 0

def Scheme.swap (X : Scheme K I Q R S) : Scheme K I Q S R where
  A := X.C
  B := X.D
  C := X.A
  D := X.B
  diag i := (add_comm _ _).trans (X.diag i)
  off i j ne := (add_comm _ _).trans (X.off j i ne.symm)

def Scheme.dual (X : Scheme K I Q R S) : Scheme K I Q R S where
  A i := (X.B i)ᵀ
  B i := (X.A i)ᵀ
  C i := (X.D i)ᵀ
  D i := (X.C i)ᵀ
  diag i := by rw [← transpose_mul,← transpose_mul,← transpose_add,X.diag,transpose_one]
  off i j ne := by
    rw [← transpose_mul,← transpose_mul,← transpose_add,X.off j i ne.symm,transpose_zero]

/-- Two different choices for the last step charge both inputs. -/
theorem Scheme.skew (X : Scheme K I Q R S) {i j k : I}
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    2 * Fintype.card Q + (X.D i).rank ≤
      (X.A i).rank + 2 * Fintype.card S + Fintype.card R := by
  have aux (a b : I) (ia : i ≠ a) (ab : a ≠ b) (bi : b ≠ i) :
      Fintype.card Q + (X.D i).rank + (X.D a).rank + (X.B b).rank ≤
        (X.A i).rank + 2 * Fintype.card S + Fintype.card R :=
    cross_walk X.swap.A X.swap.B X.swap.C X.swap.D (X.swap.diag i)
      (X.swap.off i a ia) (X.swap.off b a ab.symm) (X.swap.off b i bi)
  have l := aux j k ij jk ki
  have r := aux k j ki.symm jk.symm ij.symm
  have a := input_bill _ _ _ _ (X.diag j)
  have b := input_bill _ _ _ _ (X.diag k)
  omega

theorem Scheme.defect (X : Scheme K I Q R S) {i j k : I}
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    6 * Fintype.card Q + (X.B i).rank + (X.D i).rank +
      (X.A i).rank + (X.C i).rank ≤ 6 * (Fintype.card R + Fintype.card S) := by
  have aux (Z : Scheme K I Q R S) :
      3 * Fintype.card Q + (Z.B j).rank + (Z.D j).rank + (Z.B i).rank + (Z.D i).rank ≤
        (Z.A j).rank + (Z.C j).rank + 3 * (Fintype.card R + Fintype.card S) := by
    have a := cross_walk Z.A Z.B Z.C Z.D (Z.diag j)
      (Z.off j i ij.symm) (Z.off k i ki) (Z.off k j jk.symm)
    have b := cross_walk Z.C Z.D Z.A Z.B ((add_comm _ _).trans (Z.diag j))
      ((add_comm _ _).trans (Z.off i j ij)) ((add_comm _ _).trans (Z.off i k ki.symm))
      ((add_comm _ _).trans (Z.off j k jk))
    have z := input_bill _ _ _ _ (Z.diag k)
    omega
  have a := aux X
  have b := aux X.dual
  simp only [dual,rank_transpose] at b
  omega

theorem Scheme.pivot_bound (X : Scheme K I Q R S) {i j k : I}
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    9 * Fintype.card Q + 2 * (X.D i).rank ≤ 7 * Fintype.card R + 8 * Fintype.card S := by
  have e := rank_plus (X.A i * X.B i) (X.C i * X.D i)
  rw [X.diag,rank_one] at e
  have a := rank_mul_le_right (X.A i) (X.B i)
  have b := rank_mul_le_left (X.C i) (X.D i)
  have c := X.defect ij jk ki
  have f := X.skew ij jk ki
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
