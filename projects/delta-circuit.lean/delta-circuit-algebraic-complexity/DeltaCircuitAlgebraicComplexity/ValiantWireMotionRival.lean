import DeltaCircuitAlgebraicComplexity.ValiantWireMotionTurn

/-! Reject rivals which are parallel to the moved direction or
invisible to its opposite contraction. Every normalized dual vector
must see a first-end fibre of at least one of the remaining rivals. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

namespace Motion

def fibre (s : Bool) (e : E) (F : Table E K w) (z : Input E w) (t : Fin w) :=
  F (edit s e z t)

def visible (s : Bool) (e : E) (d : Fin w → K) (F : Table E K w) :=
  ∃ z, ∑ t, d t * fibre s e F z t ≠ 0

omit [Fintype E] in
theorem visible_of_change {s : Bool} {e : E} {b d : Fin w → K} {F : Table E K w}
    (h : Changes s e (dyad b d) F) : visible s e d F := by
  by_contra! no
  unfold visible at no
  push Not at no
  apply h 0
  funext z
  change (∑ t, b (Dual.read s e z) * d t * fibre s e F z t) = _
  simp only [mul_assoc,← mul_sum,no,mul_zero,zero_smul,Pi.zero_apply]

def Rival (a : I → Ends E Bool) (o : Input E w) (u v : I → Table E K w)
    (i : I) (e : E) (b : Fin w → K) (j : I) : Prop :=
  j ≠ i ∧ (a j).1 e ≠ (a j).2 e ∧
    ¬ along e b (piece (a j) o (u j) (v j)) ∧
    visible true e b (piece (a j) o (u j) (v j))

end Motion
open Motion

theorem Preferred.rival (h : Preferred penalty m o a u v) (i : I) (e : E)
    (back : e ∈ backwards (a i)) {b d : Fin w → K}
    (line : along e b (piece (a i) o (u i) (v i))) (norm : ∑ t, d t * b t = 1) :
    ∃ j, Rival a o u v i e b j ∧ visible false e d (piece (a j) o (u j) (v j)) := by
  have less : penalty (straight (a i) {e}) < penalty (a i) := by
    have val := straight_gain (a i) {e} (singleton_subset_iff.mpr back)
    rw [card_singleton] at val
    omega
  have wd : m ≤ crossings (straight (a i) {e}) := by rw [straight_width]; exact h.wide i
  obtain ⟨j,diff,fail⟩ := h.obstruction i e _ _ wd less (turned back line norm)
  obtain ⟨split,left,right⟩ := active fail
  have turn : flip (dyad b d) = dyad d b := by funext x y; exact mul_comm _ _
  rw [turn] at right
  refine ⟨j,⟨diff,split,fun same => ?_,visible_of_change right⟩,visible_of_change left⟩
  exact left 1 (by rw [fixed same norm,one_smul])

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
