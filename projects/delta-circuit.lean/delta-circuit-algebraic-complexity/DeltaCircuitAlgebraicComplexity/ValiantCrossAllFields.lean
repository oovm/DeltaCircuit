import DeltaCircuitAlgebraicComplexity.ValiantCrossFive
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Factor before extending the field: neither the number of addresses nor the two budgets change. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I R S Q : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S]

def Scheme.extend (X : Scheme K I Q R S) {E : Type} [Field E] (f : K →+* E) :
    Scheme E I Q R S where
  A i := (X.A i).map f
  B i := (X.B i).map f
  C i := (X.C i).map f
  D i := (X.D i).map f
  diag i := by
    rw [← Matrix.map_mul,← Matrix.map_mul]
    apply Matrix.ext
    intro x y
    have e := congrArg (fun M : Matrix Q Q K => f (M x y)) (X.diag i)
    simpa only [Matrix.add_apply,Matrix.map_apply,map_add,Matrix.one_apply,
      apply_ite f,map_zero,map_one] using e
  off i j ne := by
    rw [← Matrix.map_mul,← Matrix.map_mul]
    apply Matrix.ext
    intro x y
    have e := congrArg (fun M : Matrix Q Q K => f (M x y)) (X.off i j ne)
    simpa only [Matrix.add_apply,Matrix.map_apply,map_add,Matrix.zero_apply,map_zero] using e

def Scheme.select {J : Type} (X : Scheme K I Q R S) (e : J ↪ I) :
    Scheme K J Q R S where
  A := X.A ∘ e
  B := X.B ∘ e
  C := X.C ∘ e
  D := X.D ∘ e
  diag i := X.diag (e i)
  off i j ne := X.off (e i) (e j) (e.injective.ne ne)

variable [Fintype I] [DecidableEq I]

theorem Joint.scheme {F G : EndMat (I × Q) K} (eq : Joint F G) :
    Nonempty (Scheme K I Q (Fin F.rank) (Fin G.rank)) := by
  obtain ⟨A,B,_,_,ab,_,_⟩ := split_rank F
  obtain ⟨C,D,_,_,cd,_,_⟩ := split_rank G
  let U (a : I) := A.submatrix (Prod.mk a) id
  let V (a : I) := B.submatrix id (Prod.mk a)
  let W (a : I) := C.submatrix (Prod.mk a) id
  let T (a : I) := D.submatrix id (Prod.mk a)
  have e (a b : I) (x y : Q) : (U a * V b + W b * T a) x y =
      (1 : Matrix I I K) a b * (1 : EndMat Q K) x y := by
    refine Eq.trans ?_ (eq a b x y)
    exact congrArg₂ (· + ·) (congrFun (congrFun ab (a,x)) (b,y))
      (congrFun (congrFun cd (b,x)) (a,y))
  exact ⟨⟨U,V,W,T,
    fun a => Matrix.ext fun x y => by rw [e,one_apply_eq,one_mul],
    fun a b ne => Matrix.ext fun x y => by rw [e,one_apply_ne ne,zero_mul]; rfl⟩⟩

theorem Joint.five {F G : EndMat (I × Q) K} (eq : Joint F G) (h : 5 ≤ Fintype.card I) :
    378 * Fintype.card Q ≤ 283 * (F.rank + G.rank) := by
  obtain ⟨X⟩ := eq.scheme
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 5) ≤ Fintype.card I by simpa)
  have res := ((X.select e).extend (algebraMap K (AlgebraicClosure K))).five
  simpa only [Fintype.card_fin] using res

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
