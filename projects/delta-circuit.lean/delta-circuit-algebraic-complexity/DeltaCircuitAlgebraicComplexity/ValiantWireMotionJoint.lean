import DeltaCircuitAlgebraicComplexity.ValiantWireMotionSpan

/-! Join the two backgrounds on the original cut. A rival must
supply a nonzero contraction of one actual two-end slice, not just
two responses to unrelated assignments. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Motion
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E : Type} [Field K] {w : ℕ} {e : E} {c : Ends E Bool}
  {o : Input E w} {U V : Table E K w} {M : Fin w → Fin w → K}

def joinAt (c : Ends E Bool) (e : E) (x y : Input E w) :=
  if c.1 e then splice c y x else splice c x y

theorem join_edit (cross : c.1 e ≠ c.2 e) (x y : Input E w) (t k : Fin w) :
    edit true e (edit false e (joinAt c e x y) t) k =
    joinAt c e (edit false e x t) (edit true e y k) := by
  cases l : c.1 e <;> cases r : c.2 e <;>
    simp [l,r] at cross
  all_goals simp only [joinAt,l,Bool.false_eq_true,↓reduceIte,edit_cut,
    show Dual.read false e c = c.1 e from rfl,show Dual.read true e c = c.2 e from rfl,r]

theorem join_product (c : Ends E Bool) (e : E) (x y : Input E w) :
    piece c o U V (joinAt c e x y) * piece c o U V (joinAt c e y x) =
      piece c o U V x * piece c o U V y := by
  cases h : c.1 e <;> simp only [joinAt,h,Bool.false_eq_true,↓reduceIte,piece,
    splice_left,splice_right] <;> ring

def contracted (e : E) (b : Fin w → K) (F : Table E K w) (z : Input E w) (t : Fin w) :=
  ∑ k, b k * F (edit true e (edit false e z t) k)

theorem join_contraction (cross : c.1 e ≠ c.2 e) (b : Fin w → K)
    (x y : Input E w) (t : Fin w) :
    contracted e b (piece c o U V) (joinAt c e x y) t * piece c o U V (joinAt c e y x) =
      fibre false e (piece c o U V) x t * ∑ k, b k * fibre true e (piece c o U V) y k := by
  unfold contracted fibre
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have swap : joinAt c e (edit true e y k) (edit false e x t) = joinAt c e y x := by
    cases l : c.1 e <;> cases r : c.2 e <;> simp [l,r] at cross
    all_goals
      apply Prod.ext <;> funext j <;> by_cases h : j = e
      all_goals simp [joinAt,edit,splice,h,l,r]
  rw [join_edit cross, mul_assoc, ← swap, join_product]
  exact mul_left_comm _ _ _

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Motion
