import DeltaCircuitAlgebraicComplexity.ValiantWireDualLocal

/-! The same pair acts on the whole decomposition. Truncation on
all other wires uses the same coordinates at both ends. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype I] {v w : ℕ}

def row (P : Pair K v w) (x t : Fin w) : K :=
  if h : x.val < v then P.A ⟨x.val,h⟩ t else 0

def col (P : Pair K v w) (x t : Fin w) : K :=
  if h : x.val < v then P.B t ⟨x.val,h⟩ else 0

def pad (le : v ≤ w) : Box.Map E v w := fun _ => Fin.castLEEmb le

def compress (i : E) (le : v ≤ w) (P : Pair K v w) (F : Ends E (Fin w) → K) :=
  Box.pull (pad le) (shift true i (col P) (shift false i (row P) F))

def put (i : E) (le : v ≤ w) (z : Ends E (Fin v)) (r t : Fin w) : Ends E (Fin w) :=
  (Function.update (Box.lift (pad le) z).1 i r,Function.update (Box.lift (pad le) z).2 i t)

theorem formula (i : E) (le : v ≤ w) (P : Pair K v w)
    (F : Ends E (Fin w) → K) (z : Ends E (Fin v)) :
    compress i le P F z =
      ∑ t, P.B t (z.2 i) * ∑ r, P.A (z.1 i) r * F (put i le z r t) := by
  have ra (x : Fin v) (r : Fin w) : row P (Fin.castLE le x) r = P.A x r := by
    simp [row,x.isLt]
  have cb (y : Fin v) (t : Fin w) : col P (Fin.castLE le y) t = P.B t y := by
    simp [col,y.isLt]
  unfold compress Box.pull shift
  apply sum_congr rfl
  intro t _
  rw [show col P (read true i (Box.lift (pad le) z)) t = _ from cb (z.2 i) t]
  congr 1
  apply sum_congr rfl
  intro r _
  exact congrArg (· * F (put i le z r t)) (ra (z.1 i) r)

theorem put_iff (i : E) (le : v ≤ w) (z : Ends E (Fin v)) (r t : Fin w) :
    (put i le z r t).1 = (put i le z r t).2 ↔
      r = t ∧ ∀ j, j ≠ i → z.1 j = z.2 j := by
  constructor
  · intro eq
    refine ⟨by simpa [put] using congrFun eq i,fun j ne => ?_⟩
    apply (pad (E := E) le j).injective
    simpa only [put,Function.update_of_ne ne,Box.lift] using congrFun eq j
  · rintro ⟨rfl,h⟩
    funext j
    by_cases ne : j = i
    · simp [put,ne]
    · simp [put,ne,Box.lift,h j ne]

theorem target (i : E) (le : v ≤ w) (P : Pair K v w) :
    compress i le P (agree K) = agree K := by
  funext z
  rw [formula]
  by_cases ext : ∀ j, j ≠ i → z.1 j = z.2 j
  · have diag : z.1 = z.2 ↔ z.1 i = z.2 i := by
      refine ⟨fun h => congrFun h i,fun h => ?_⟩
      funext j
      by_cases e : j = i
      · exact e.symm ▸ h
      · exact ext j e
    have entry (t : Fin w) : (∑ r, P.A (z.1 i) r * agree K (put i le z r t)) =
        P.A (z.1 i) t := by
      rw [sum_eq_single t]
      · have h : agree K (put i le z t t) = 1 :=
          ite_eq_left ((put_iff i le z t t).mpr ⟨rfl,ext⟩)
        rw [h,mul_one]
      · intro r _ ne
        have h : agree K (put i le z r t) = 0 :=
          ite_eq_right (fun e => ne ((put_iff i le z r t).mp e).1)
        rw [h,mul_zero]
      · simp
    simp_rw [entry]
    trans (P.A * P.B) (z.1 i) (z.2 i)
    · rw [Matrix.mul_apply]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    · rw [P.dual,Matrix.one_apply]
      by_cases h : z.1 i = z.2 i
      · exact (ite_eq_left h).trans (ite_eq_left (diag.mpr h)).symm
      · exact (ite_eq_right h).trans (ite_eq_right (mt diag.mp h)).symm
  · have ne : z.1 ≠ z.2 := fun h => ext fun j _ => congrFun h j
    have zero (r t : Fin w) : agree K (put i le z r t) = 0 :=
      ite_eq_right (fun h => ext ((put_iff i le z r t).mp h).2)
    have right : agree K z = 0 := ite_eq_right ne
    rw [right]
    simp [zero]

theorem total (i : E) (le : v ≤ w) (P : Pair K v w)
    (F : I → Ends E (Fin w) → K) (eq : ∀ z, agree K z = ∑ j, F j z) (z : Ends E (Fin v)) :
    agree K z = ∑ j, compress i le P (F j) z := by
  refine (congrFun (target i le P) z).symm.trans ?_
  rw [show (agree K : Ends E (Fin w) → K) = fun z => ∑ j, F j z from funext eq]
  unfold compress Box.pull
  rw [show shift false i (row P) (fun z => ∑ j, F j z) =
    fun z => ∑ j, shift false i (row P) (F j) z from funext (shift_sum _ _ _ _)]
  exact shift_sum _ _ _ _ _

theorem monotone [Fintype E] (i : E) (le : v ≤ w) (P : Pair K v w)
    (a : Ends E Bool) (F : Ends E (Fin w) → K) :
    cutRank a (compress i le P F) ≤ cutRank a F :=
  (Box.monotone _ _ _).trans ((shift_rank _ _ _ _ _).trans (shift_rank _ _ _ _ _))

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
