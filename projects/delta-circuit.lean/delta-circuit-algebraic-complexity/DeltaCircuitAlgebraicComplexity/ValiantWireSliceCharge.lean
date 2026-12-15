import DeltaCircuitAlgebraicComplexity.ValiantWireSliceBasis
import DeltaCircuitAlgebraicComplexity.ValiantWireProjection

/-! The cost of changing the test cut is counted separately for each
native product. Outside samples are shared by the entire selected sum. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

variable {X : Type} [Fintype X]

omit [Fintype E] [Fintype I] in
theorem frozen_piece (J : Set E) (s z : Input E w) (c : Ends E Bool)
    (f g : Table E K w) :
    piece c o f g (install J s z) =
      piece c o (fun p => f (install J p (splice c z o)))
        (fun p => g (install J p (splice c o z))) s := by
  have left : splice c (install J s z) o = install J (splice c s o) (splice c z o) := by
    apply Prod.ext <;> funext e <;> by_cases he : e ∈ J <;> simp [install,splice,he]
  have right : splice c o (install J s z) = install J (splice c o s) (splice c o z) := by
    apply Prod.ext <;> funext e <;> by_cases he : e ∈ J <;> simp [install,splice,he]
  simp only [piece,left,right]

theorem Least.slice_charge (h : Least m o a u v) (S : Finset I) (ne : S.Nonempty)
    (J : Set E) (side : I → Bool) (locality : ∀ i ∉ S, readsBlock J (a i) (side i))
    (test : X → X → Input E w) (diag : ∀ x y, onBlock K J (test x y) = if x = y then 1 else 0)
    (n : I → ℕ) (bill : ∀ i ∈ S, Charge (a i) o test (n i)) :
    Fintype.card X ≤ sliceDim J (portion S o a u v) * ∑ i ∈ S, n i := by
  obtain ⟨T,ft,z,d,_,size,_,eq⟩ := h.slice_basis S ne J side locality
  let F (t : T) (x y : X) := d t * portion S o a u v (install J (test x y) (z t))
  have low (t : T) : Separated (F t) (∑ i ∈ S, n i) := by
    let G (i : I) (x y : X) := d t * piece (a i) o (u i) (v i) (install J (test x y) (z t))
    have row (i) (hi : i ∈ S) : Separated (G i) (n i) := by
      let L := fun p => d t * u i (install J p (splice (a i) (z t) o))
      let R := fun p => v i (install J p (splice (a i) o (z t)))
      have same : G i = fun x y => piece (a i) o L R (test x y) := by
        funext x y
        unfold G
        rw [frozen_piece]
        simp only [piece,L,R,mul_assoc]
      rw [same]
      exact (bill i hi).separated L R
    have sum : F t = fun x y => ∑ i ∈ S, G i x y := by
      funext x y
      simp only [F,G,portion,Finset.sum_apply,mul_sum]
    rw [sum]
    exact Chain.Live.separated_batch S row
  have bound := (Chain.Live.separated_batch (F := F) (r := fun _ => ∑ i ∈ S, n i)
    univ (fun t _ => low t)).rank_le
  have id : Matrix.of (fun x y => ∑ t, F t x y) = (1 : Matrix X X K) := by
    ext x y
    rw [Matrix.of_apply,Matrix.one_apply,← diag]
    exact (eq (test x y)).symm
  rw [id,Matrix.rank_one,sum_const,card_univ,smul_eq_mul,size] at bound
  exact bound

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
