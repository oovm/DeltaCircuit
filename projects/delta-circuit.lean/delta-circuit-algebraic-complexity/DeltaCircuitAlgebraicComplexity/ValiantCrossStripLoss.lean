import DeltaCircuitAlgebraicComplexity.ValiantCrossStripCube

/-! Test both orientations directly on the two given matrices with no rank factorization in the statement. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype I] [DecidableEq I] [Nonempty Q]

/-- Both strips are measured on the original matrices, after all
cancellations. Neither strip has to contain an invertible block. -/
theorem Joint.saturated {F G : EndMat (I × Q) K} (h : Joint F G) (a : I)
    (row : (F.submatrix (Prod.mk a) id).rank = F.rank)
    (col : (G.submatrix id (Prod.mk a)).rank = G.rank) :
    2 ^ (Fintype.card I - 1) ≤ 2 * Fintype.card Q ^ 3 := by
  obtain ⟨A,B,_,_,ab,_,_⟩ := split_rank F
  obtain ⟨C,D,_,_,cd,_,_⟩ := split_rank G
  let U (i : I) := A.submatrix (Prod.mk i) id
  let V (i : I) := B.submatrix id (Prod.mk i)
  let W (i : I) := C.submatrix (Prod.mk i) id
  let T (i : I) := D.submatrix id (Prod.mk i)
  have e (i j : I) (x y : Q) : (U i * V j + W j * T i) x y =
      (1 : Matrix I I K) i j * (1 : EndMat Q K) x y := by
    refine Eq.trans ?_ (h i j x y)
    exact congrArg₂ (· + ·) (congrFun (congrFun ab (i,x)) (j,y))
      (congrFun (congrFun cd (j,x)) (i,y))
  let X : Scheme K I Q (Fin F.rank) (Fin G.rank) :=
    ⟨U,V,W,T,fun i => Matrix.ext fun x y => by rw [e,one_apply_eq,one_mul],
      fun i j ne => Matrix.ext fun x y => by rw [e,one_apply_ne ne,zero_mul]; rfl⟩
  have f : U a * B = F.submatrix (Prod.mk a) id :=
    Matrix.ext fun x y => congrFun (congrFun ab (a,x)) y
  have g : C * T a = G.submatrix id (Prod.mk a) :=
    Matrix.ext fun x y => congrFun (congrFun cd x) (a,y)
  have ar := rank_mul_le_left (U a) B
  have dr := rank_mul_le_right C (T a)
  rw [f,row] at ar
  rw [g,col] at dr
  exact X.full_strips a (by rw [Fintype.card_fin]; exact ar)
    (by rw [Fintype.card_fin]; exact dr)

/-- A large address set forces a genuine loss at every pivot. -/
theorem Joint.strip_loss {F G : EndMat (I × Q) K} (h : Joint F G)
    (large : 2 * Fintype.card Q ^ 3 < 2 ^ (Fintype.card I - 1)) (a : I) :
    (F.submatrix (Prod.mk a) id).rank + (G.submatrix id (Prod.mk a)).rank <
      F.rank + G.rank := by
  have f := rank_submatrix_le F (Prod.mk a) id
  have g := rank_submatrix_le G id (Prod.mk a)
  by_contra! high
  exact (not_le_of_gt large) (h.saturated a (by omega) (by omega))

/-- The same implementation also has to pass the opposite orientation. -/
theorem Joint.both_losses {F G : EndMat (I × Q) K} (h : Joint F G)
    (large : 2 * Fintype.card Q ^ 3 < 2 ^ (Fintype.card I - 1)) (a : I) :
    (F.submatrix (Prod.mk a) id).rank + (G.submatrix id (Prod.mk a)).rank <
      F.rank + G.rank ∧
    (G.submatrix (Prod.mk a) id).rank + (F.submatrix id (Prod.mk a)).rank <
      G.rank + F.rank := by
  have rev : Joint G F := by
    intro i j x y
    rw [add_comm,h j i x y]
    have sym : (1 : Matrix I I K) j i = (1 : Matrix I I K) i j := by
      simp [Matrix.one_apply,eq_comm]
    rw [sym]
  exact ⟨h.strip_loss large a,rev.strip_loss large a⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
