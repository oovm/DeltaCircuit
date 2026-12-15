import DeltaCircuitAlgebraicComplexity.ValiantCrossReverseWalk

/-! Both address sets can be tested on the same two opposite flattenings. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K Q I R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [Fintype I] [DecidableEq I]

def Joint (F G : Matrix (I × Q) (I × Q) K) : Prop :=
  ∀ i j x y, F (i,x) (j,y) + G (j,x) (i,y) =
    (1 : Matrix I I K) i j * (1 : EndMat Q K) x y

theorem Joint.floor {F G : Matrix (I × Q) (I × Q) K} (eq : Joint F G)
    {i j k : I} (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    4 * Fintype.card Q ≤ 3 * (F.rank + G.rank) := by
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
  have h := four_thirds U V W T
    (fun a => Matrix.ext fun x y => by rw [e,one_apply_eq,one_mul])
    (fun a b ne => Matrix.ext fun x y => by rw [e,one_apply_ne ne,zero_mul]; rfl) ij jk ki
  simpa only [Fintype.card_fin] using h

omit [Fintype Q] [Fintype I] in
theorem Joint.flip {F G : Matrix (I × Q) (I × Q) K} (eq : Joint F G) :
    Joint (F.submatrix Prod.swap Prod.swap) (Gᵀ.submatrix Prod.swap Prod.swap) := by
  intro i j x y
  exact (eq x y i j).trans (mul_comm _ _)

theorem Joint.two_sides {F G : Matrix (I × Q) (I × Q) K} (eq : Joint F G)
    {i j k : I} (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    {x y z : Q} (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) :
    4 * max (Fintype.card I) (Fintype.card Q) ≤ 3 * (F.rank + G.rank) := by
  have first := eq.floor ij jk ki
  have h := eq.flip.floor xy yz zx
  have f := rank_submatrix_le F (Prod.swap : Q × I → I × Q) (Prod.swap : Q × I → I × Q)
  have g := rank_submatrix_le Gᵀ (Prod.swap : Q × I → I × Q) (Prod.swap : Q × I → I × Q)
  rw [rank_transpose] at g
  have second := h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add f g))
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
