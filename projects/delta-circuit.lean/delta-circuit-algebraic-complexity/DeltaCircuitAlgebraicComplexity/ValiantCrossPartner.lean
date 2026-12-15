import DeltaCircuitAlgebraicComplexity.ValiantCrossSmallBudget

/-! Relate the cost of individual cancellations to the two surviving kernel dimensions. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S]

/-- A pivot which leaves little kernel must instead support high-rank
cancellation at *each* of its mismatched partners. -/
theorem Scheme.partner (X : Scheme K I Q R S) {i j : I} (ne : i ≠ j) :
    Fintype.card Q + (X.A i).rank + (X.D i).rank ≤
      2 * (X.A i * X.B j).rank + Fintype.card R + Fintype.card S := by
  have left := rank_mul_ge (X.A i) (X.B j)
  have right := rank_mul_ge (X.C j) (X.D i)
  have off : X.C j * X.D i = -(X.A i * X.B j) :=
    eq_neg_of_add_eq_zero_right (X.off i j ne)
  rw [off] at right
  have bound := minus_rank (X.A i * X.B j)
  have cost : Fintype.card Q ≤ (X.C j).rank + (X.B j).rank := X.swap.corner j
  omega

/-- A fixed small-rank mismatch leaves enough dimension for at least
one of the two kernel restrictions. This does not select a new pivot. -/
theorem Scheme.partner_or_kernel (X : Scheme K I Q R S) {i j : I} (ne : i ≠ j)
    (n p : ℕ) (hn : n + (X.D i).rank = Fintype.card Q)
    (hp : p + (X.A i).rank = Fintype.card Q) :
    3 * Fintype.card Q ≤ 2 * (X.A i * X.B j).rank + n + p +
      Fintype.card R + Fintype.card S := by
  have h := X.partner ne
  omega

/-- Both kernels can vanish. At square budgets this forces every
mismatched block at that pivot to have at least half the target rank. -/
theorem Scheme.full_partner (X : Scheme K I Q R S) {i : I}
    (a : (X.A i).rank = Fintype.card Q) (d : (X.D i).rank = Fintype.card Q)
    (cap : Fintype.card R + Fintype.card S ≤ 2 * Fintype.card Q) :
    ∀ j, i ≠ j → Fintype.card Q ≤ 2 * (X.A i * X.B j).rank := by
  intro j ne
  have h := X.partner ne
  omega

/-- In a minimal factorization the pivot ranks are ranks of the whole
row and column strips. The following estimate needs only the easy direction. -/
theorem Joint.strips [Fintype I] [DecidableEq I] {F G : EndMat (I × Q) K}
    (eq : Joint F G) {i j : I} (ne : i ≠ j) :
    Fintype.card Q + (F.submatrix (Prod.mk i) id).rank + (G.submatrix id (Prod.mk i)).rank ≤
      2 * (F.submatrix (Prod.mk i) (Prod.mk j)).rank + F.rank + G.rank := by
  obtain ⟨A,B,_,_,ab,_,_⟩ := split_rank F
  obtain ⟨C,D,_,_,cd,_,_⟩ := split_rank G
  let U (a : I) := A.submatrix (Prod.mk a) id
  let V (a : I) := B.submatrix id (Prod.mk a)
  let W (a : I) := C.submatrix (Prod.mk a) id
  let T (a : I) := D.submatrix id (Prod.mk a)
  have f (a b : I) : U a * V b = F.submatrix (Prod.mk a) (Prod.mk b) :=
    Matrix.ext fun x y => congrFun (congrFun ab (a,x)) (b,y)
  have g (a b : I) : W a * T b = G.submatrix (Prod.mk a) (Prod.mk b) :=
    Matrix.ext fun x y => congrFun (congrFun cd (a,x)) (b,y)
  have e (a b : I) (x y : Q) : (U a * V b + W b * T a) x y =
      (1 : Matrix I I K) a b * (1 : EndMat Q K) x y := by
    rw [f,g]
    exact eq a b x y
  let X : Scheme K I Q (Fin F.rank) (Fin G.rank) :=
    ⟨U,V,W,T,fun a => Matrix.ext fun x y => by rw [e,one_apply_eq,one_mul],
      fun a b h => Matrix.ext fun x y => by rw [e,one_apply_ne h,zero_mul]; rfl⟩
  have a : U i * B = F.submatrix (Prod.mk i) id :=
    Matrix.ext fun x y => congrFun (congrFun ab (i,x)) y
  have d : C * T i = G.submatrix id (Prod.mk i) :=
    Matrix.ext fun x y => congrFun (congrFun cd x) (i,y)
  have ar := rank_mul_le_left (U i) B
  have dr := rank_mul_le_right C (T i)
  rw [a] at ar
  rw [d] at dr
  have h := X.partner ne
  simp only [X,f,Fintype.card_fin] at h
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
