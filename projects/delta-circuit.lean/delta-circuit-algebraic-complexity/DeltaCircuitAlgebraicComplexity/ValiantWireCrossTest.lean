import DeltaCircuitAlgebraicComplexity.ValiantWireProjection
import DeltaCircuitAlgebraicComplexity.ValiantCrossBothSides

/-! Two incompatible tests of the same wire list. Each product pays for the cheaper of them. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset Matrix Chain.Network.Grid.CrossRead
open scoped Classical

variable {K E I A B : Type} [Field K] [Fintype I] [Fintype A] [Fintype B]
  {w : ℕ} {c : I → Ends E Bool} {o : Ends E (Fin w)}

def twist (test : A × B → A × B → Ends E (Fin w)) (x y : A × B) :=
  test (y.1,x.2) (x.1,y.2)

theorem Realizes.paired (h : Realizes K c o)
    (test : A × B → A × B → Ends E (Fin w))
    (diag : ∀ x y, (test x y).1 = (test x y).2 ↔ x = y)
    (n : I → ℕ) (locality : ∀ i, Charge (c i) o test (n i) ∨ Charge (c i) o (twist test) (n i)) :
    ∃ F G : Matrix (A × B) (A × B) K, Joint F G ∧ F.rank + G.rank ≤ ∑ i, n i := by
  obtain ⟨u,v,eq⟩ := h
  let f (i : I) (z : Ends E (Fin w)) := u i (splice (c i) z o) * v i (splice (c i) o z)
  let p (i : I) := Charge (c i) o test (n i)
  let S := univ.filter p
  let T := univ.filter fun i => ¬ p i
  let F := Matrix.of fun x y => ∑ i ∈ S, f i (test x y)
  let G := Matrix.of fun x y => ∑ i ∈ T, f i (twist test x y)
  have left := (Chain.Live.separated_batch (F := fun i x y => f i (test x y))
    (r := n) S (fun i hi => (show Charge (c i) o test (n i) from
      (mem_filter.mp hi).2).separated (u i) (v i))).rank_le
  have right := (Chain.Live.separated_batch (F := fun i x y => f i (twist test x y))
    (r := n) T (fun i hi => ((locality i).resolve_left (mem_filter.mp hi).2).separated
      (u i) (v i))).rank_le
  refine ⟨F,G,?_,(Nat.add_le_add left right).trans_eq (sum_filter_add_sum_filter_not _ p n)⟩
  intro a b x y
  change (∑ i ∈ S, f i (test (a,x) (b,y))) + (∑ i ∈ T, f i (test (a,x) (b,y))) = _
  rw [sum_filter_add_sum_filter_not _ p]
  refine (eq (test (a,x) (b,y))).symm.trans ?_
  by_cases ha : a = b <;> by_cases hx : x = y <;> simp [agree,diag,Matrix.one_apply,ha,hx]

theorem Realizes.cross_bound (h : Realizes K c o)
    (test : A × B → A × B → Ends E (Fin w))
    (diag : ∀ x y, (test x y).1 = (test x y).2 ↔ x = y)
    (n : I → ℕ) (locality : ∀ i, Charge (c i) o test (n i) ∨ Charge (c i) o (twist test) (n i))
    (six : 6 ≤ min (Fintype.card A) (Fintype.card B)) :
    181 * min (Fintype.card A) (Fintype.card B) +
      150 * max (Fintype.card A) (Fintype.card B) ≤ 150 * (∑ i, n i) + 1081 := by
  obtain ⟨F,G,joint,cost⟩ := h.paired test diag n locality
  have low := joint.both_sides six
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
