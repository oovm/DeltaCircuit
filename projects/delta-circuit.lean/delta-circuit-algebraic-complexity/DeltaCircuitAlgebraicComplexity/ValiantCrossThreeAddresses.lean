import DeltaCircuitAlgebraicComplexity.ValiantCrossWalk

/-! The two opposite flattenings must jointly pay more than the rank of any one diagonal block. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K Q I R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S]

theorem input_bill (A : Matrix Q R K) (B : Matrix R Q K)
    (C : Matrix Q S K) (D : Matrix S Q K) (eq : A*B + C*D = 1) :
    Fintype.card Q ≤ B.rank + D.rank := by
  have h := rank_plus (A*B) (C*D)
  rw [eq,rank_one] at h
  exact h.trans (Nat.add_le_add (rank_mul_le_right _ _) (rank_mul_le_right _ _))

theorem three_addresses (A : I → Matrix Q R K) (B : I → Matrix R Q K)
    (C : I → Matrix Q S K) (D : I → Matrix S Q K)
    (diag : ∀ i, A i * B i + C i * D i = 1)
    (off : ∀ i j, i ≠ j → A i * B j + C j * D i = 0)
    {i j k : I} (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    5 * Fintype.card Q ≤ 4 * (Fintype.card R + Fintype.card S) := by
  have l := cross_walk A B C D (diag i) (off i j ij) (off k j jk.symm) (off k i ki)
  have r := cross_walk C D A B ((add_comm _ _).trans (diag i))
    ((add_comm _ _).trans (off j i ij.symm)) ((add_comm _ _).trans (off j k jk))
    ((add_comm _ _).trans (off i k ki.symm))
  have ia := input_bill _ _ _ _ (diag i)
  have ib := input_bill _ _ _ _ (diag j)
  have ic := input_bill _ _ _ _ (diag k)
  have ca := rank_le_card_width (A i)
  have cc := rank_le_card_width (C i)
  omega

/-- The two matrices read the *same* table in opposite orientations.
Neither matrix is assumed to come from a particular network. -/
theorem two_ranks [Fintype I] (F G : Matrix (I × Q) (I × Q) K)
    (diag : ∀ i x y, F (i,x) (i,y) + G (i,x) (i,y) = (1 : EndMat Q K) x y)
    (off : ∀ i j, i ≠ j → ∀ x y, F (i,x) (j,y) + G (j,x) (i,y) = 0)
    {i j k : I} (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    5 * Fintype.card Q ≤ 4 * (F.rank + G.rank) := by
  obtain ⟨A,B,_,_,ab,_,_⟩ := split_rank F
  obtain ⟨C,D,_,_,cd,_,_⟩ := split_rank G
  let U (a : I) := A.submatrix (Prod.mk a) id
  let V (a : I) := B.submatrix id (Prod.mk a)
  let W (a : I) := C.submatrix (Prod.mk a) id
  let T (a : I) := D.submatrix id (Prod.mk a)
  have eq (a b : I) (x y : Q) :
      (U a * V b + W b * T a) x y = F (a,x) (b,y) + G (b,x) (a,y) := by
    exact congrArg₂ (· + ·) (congrFun (congrFun ab (a,x)) (b,y))
      (congrFun (congrFun cd (b,x)) (a,y))
  have h := three_addresses U V W T
    (fun a => Matrix.ext fun x y => (eq a a x y).trans (diag a x y))
    (fun a b ne => Matrix.ext fun x y => (eq a b x y).trans (off a b ne x y)) ij jk ki
  simpa only [Fintype.card_fin] using h

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
