import DeltaCircuitAlgebraicComplexity.ValiantWireDualPair

/-! Each endpoint map acts on only one side of every cut, even when
the chosen side differs from cut to cut. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype I] {w : ℕ}

def read {Q : Type} (s : Bool) (i : E) (z : Ends E Q) := if s then z.2 i else z.1 i

def edit {Q : Type} (s : Bool) (i : E) (z : Ends E Q) (t : Q) : Ends E Q :=
  if s then (z.1,Function.update z.2 i t) else (Function.update z.1 i t,z.2)

def shift (s : Bool) (i : E) (M : Fin w → Fin w → K)
    (F : Ends E (Fin w) → K) (z : Ends E (Fin w)) : K :=
  ∑ t, M (read s i z) t * F (edit s i z t)

theorem shift_sum (s : Bool) (i : E) (M : Fin w → Fin w → K)
    (F : I → Ends E (Fin w) → K) (z : Ends E (Fin w)) :
    shift s i M (fun u => ∑ j, F j u) z = ∑ j, shift s i M (F j) z := by
  simp only [shift,mul_sum]
  rw [sum_comm]

theorem read_cut {Q : Type} (a : Ends E Bool) (s : Bool) (i : E) (x y : Ends E Q) :
    read s i (splice a x y) = if read s i a then read s i y else read s i x := by
  cases s <;> rfl

theorem edit_cut {Q : Type} (a : Ends E Bool) (s : Bool) (i : E) (x y : Ends E Q) (t : Q) :
    edit s i (splice a x y) t =
      if read s i a then splice a x (edit s i y t) else splice a (edit s i x t) y := by
  cases s <;> apply Prod.ext <;> funext j <;> by_cases e : j = i
  all_goals
    first
    | solve | subst j; cases h : a.1 i <;> cases g : a.2 i <;> simp [edit,read,splice,h,g]
    | solve | cases h : a.1 i <;> cases g : a.2 i <;> simp [edit,read,splice,h,g,e]

theorem shift_rank [Fintype E] (s : Bool) (i : E) (M : Fin w → Fin w → K)
    (a : Ends E Bool) (F : Ends E (Fin w) → K) :
    cutRank a (shift s i M F) ≤ cutRank a F := by
  obtain ⟨T,ft,U,V,num,h⟩ := factor_rank (fun x y => F (splice a x y))
  apply cutRank_le
  cases side : read s i a
  · refine ⟨T,ft,fun j => shift s i M (U j),V,num,fun x y => ?_⟩
    simp only [shift,edit_cut,read_cut,side,Bool.false_eq_true,↓reduceIte,h,mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun t _ => (mul_assoc _ _ _).symm
  · refine ⟨T,ft,U,fun j => shift s i M (V j),num,fun x y => ?_⟩
    simp only [shift,edit_cut,read_cut,side,↓reduceIte,h,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun t _ => mul_left_comm _ _ _

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
