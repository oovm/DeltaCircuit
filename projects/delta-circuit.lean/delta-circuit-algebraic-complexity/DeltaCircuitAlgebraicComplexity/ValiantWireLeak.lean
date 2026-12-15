import DeltaCircuitAlgebraicComplexity.ValiantWireIdeal
import DeltaCircuitAlgebraicComplexity.ValiantCutBuckets
import DeltaCircuitAlgebraicComplexity.ValiantEdgeProbe

/-! A common test can use distinct local messages for every product in the list. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset
open scoped Classical

variable {K E I X : Type} [Field K] [Fintype I] [Fintype X] {w : ℕ}
  {c : I → Ends E Bool} {o : Ends E (Fin w)}

/-- A row and column are tested together. Each product may decode their
two sides in either order, using just its own pair of messages. -/
def Charge (a : Ends E Bool) (o : Ends E (Fin w)) (test : X → X → Ends E (Fin w))
    (n : ℕ) : Prop :=
  ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V) (r : X → U) (s : X → V)
    (f : X → V → Ends E (Fin w)) (g : U × X → Ends E (Fin w)),
    Fintype.card U * Fintype.card V = n ∧
    ((∀ x y, splice a (test x y) o = f x (s y) ∧ splice a o (test x y) = g (r x,y)) ∨
     (∀ x y, splice a o (test x y) = f x (s y) ∧ splice a (test x y) o = g (r x,y)))

omit [Fintype X] in
theorem Charge.separated {a : Ends E Bool} {test : X → X → Ends E (Fin w)} {n : ℕ}
    (h : Charge a o test n) (u v : Ends E (Fin w) → K) :
    Separated (fun x y => u (splice a (test x y) o) * v (splice a o (test x y))) n := by
  obtain ⟨U,V,fu,fv,r,s,f,g,rfl,first | second⟩ := h
  · simp only [fun x y => (first x y).1,fun x y => (first x y).2]
    exact Chain.EdgeProbe.coded (g := fun p q x y => u (f x q) * v (g (p,y))) r s
      (fun _ _ => Separated.single _ _)
  · simp only [fun x y => (second x y).1,fun x y => (second x y).2,
      show ∀ x y, u (g (r x,y)) * v (f x (s y)) = _ from fun x y => mul_comm _ _]
    exact Chain.EdgeProbe.coded (g := fun p q x y => v (f x q) * u (g (p,y))) r s
      (fun _ _ => Separated.single _ _)

theorem Realizes.leak (h : Realizes K c o) (test : X → X → Ends E (Fin w))
    (diag : ∀ x y, (test x y).1 = (test x y).2 ↔ x = y)
    (n : I → ℕ) (locality : ∀ i, Charge (c i) o test (n i)) :
    Fintype.card X ≤ ∑ i, n i := by
  obtain ⟨u,v,eq⟩ := h
  let f (i : I) (x y : X) := u i (splice (c i) (test x y) o) * v i (splice (c i) o (test x y))
  have bound := (Chain.Live.separated_batch (F := f) (r := n) univ
    (fun i _ => (locality i).separated (u i) (v i))).rank_le
  have id : Matrix.of (fun x y => ∑ i, f i x y) = (1 : Matrix X X K) := by
    ext x y
    rw [Matrix.of_apply,Matrix.one_apply]
    refine (eq (test x y)).symm.trans ?_
    simp [agree,diag]
  rw [id,Matrix.rank_one] at bound
  exact bound

theorem unit_of_leak [Fintype E] (test : X → X → Ends E (Fin w))
    (diag : ∀ x y, (test x y).1 = (test x y).2 ↔ x = y)
    (n : I → ℕ) (locality : ∀ i, Charge (c i) o test (n i))
    (gap : ∑ i, n i < Fintype.card X) :
    (1 : Equations I E w) ∈ relations c o :=
  unit_iff_no_finite_solution.mpr fun _ _ _ h => (not_lt_of_ge (h.leak test diag n locality)) gap

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
