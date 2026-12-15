import DeltaCircuitAlgebraicComplexity.ValiantWireFiberBound
import DeltaCircuitAlgebraicComplexity.ValiantWireCrossTest

/-! Keep a single exact local table while allowing each net subtotal
to use the cheaper of two incompatible matrix readings. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

open Matrix Chain.Network.Grid.CrossRead

variable {A B : Type} [Fintype A] [Fintype B] {J : Set E}

def viewed (test : A × B → A × B → Input E w) (F : Table E K w) :=
  Matrix.of fun x y => F (test x y)

def bestView (test : A × B → A × B → Input E w) (F : Table E K w) :=
  min (viewed test F).rank (viewed (twist test) F).rank

omit [Fintype E] [Fintype I] in
theorem paired_views (S : Finset I) (F : I → Table E K w)
    (eq : ∀ s, onBlock K J s = ∑ i ∈ S, F i s)
    (test : A × B → A × B → Input E w)
    (diag : ∀ x y, onBlock K J (test x y) = if x = y then 1 else 0) :
    ∃ L R : Matrix (A × B) (A × B) K, Joint L R ∧
      L.rank + R.rank ≤ ∑ i ∈ S, bestView test (F i) := by
  let cost := fun i => bestView test (F i)
  let p := fun i => (viewed test (F i)).rank ≤ (viewed (twist test) (F i)).rank
  let U := S.filter p
  let V := S.filter fun i => ¬ p i
  let L := Matrix.of fun x y => ∑ i ∈ U, F i (test x y)
  let R := Matrix.of fun x y => ∑ i ∈ V, F i (twist test x y)
  have left (i : I) (hi : i ∈ U) : Separated (fun x y => F i (test x y)) (cost i) := by
    have e := (mem_filter.mp hi).2
    change Separated _ (bestView test (F i))
    rw [bestView,min_eq_left e]
    exact factor_rank _
  have right (i : I) (hi : i ∈ V) : Separated (fun x y => F i (twist test x y)) (cost i) := by
    have e := le_of_not_ge (mem_filter.mp hi).2
    change Separated _ (bestView test (F i))
    rw [bestView,min_eq_right e]
    exact factor_rank _
  have l : L.rank ≤ ∑ i ∈ U, cost i :=
    (Chain.Live.separated_batch (F := fun i x y => F i (test x y)) U left).rank_le
  have r : R.rank ≤ ∑ i ∈ V, cost i :=
    (Chain.Live.separated_batch (F := fun i x y => F i (twist test x y)) V right).rank_le
  refine ⟨L,R,?_,(Nat.add_le_add l r).trans_eq (sum_filter_add_sum_filter_not S p cost)⟩
  intro a b x y
  change (∑ i ∈ S.filter p, F i (test (a,x) (b,y))) +
    (∑ i ∈ S.filter (fun i => ¬ p i), F i (test (a,x) (b,y))) = _
  rw [sum_filter_add_sum_filter_not S p,← eq,diag]
  by_cases ha : a = b <;> by_cases hx : x = y <;> simp [Matrix.one_apply,ha,hx]

omit [Fintype E] [Fintype I] in
theorem paired_floor (S : Finset I) (F : I → Table E K w)
    (eq : ∀ s, onBlock K J s = ∑ i ∈ S, F i s)
    (test : A × B → A × B → Input E w)
    (diag : ∀ x y, onBlock K J (test x y) = if x = y then 1 else 0)
    (six : 6 ≤ min (Fintype.card A) (Fintype.card B)) :
    181 * min (Fintype.card A) (Fintype.card B) +
      150 * max (Fintype.card A) (Fintype.card B) ≤
        150 * (∑ i ∈ S, bestView test (F i)) + 1081 := by
  obtain ⟨L,R,joint,cost⟩ := paired_views S F eq test diag
  have low := joint.both_sides six
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
