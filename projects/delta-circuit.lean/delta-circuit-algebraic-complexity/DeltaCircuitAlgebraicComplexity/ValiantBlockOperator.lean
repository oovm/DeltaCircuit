import DeltaCircuitAlgebraicComplexity.ValiantSparseOperators

/-! Replace one block by the linear interpolant on its unit vectors.
The maps commute and preserve all one-hot readings. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.BlockRead
open MvPolynomial Finset SparseOperators

variable {I A K : Type} [DecidableEq I] [DecidableEq A] [Field K]

abbrev Poly (I A K : Type) [Field K] := MvPolynomial (I × A) K

def pin (i : I) (a : A) (j : I × A) : Poly I A K :=
  if j.1 = i then (if a = j.2 then 1 else 0) else X j

theorem pin_simple (i : I) (a : A) : Simple (pin (K := K) i a) := by
  intro j
  unfold pin
  split
  · left
    split
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩
  · exact .inr ⟨_,rfl⟩

variable [Fintype A]

def fixBlock (i : I) : Poly I A K →+ Poly I A K where
  toFun p := ∑ a : A, X (i,a) * bind₁ (pin i a) p
  map_zero' := by simp
  map_add' := by intro p q; simp [mul_add,sum_add_distrib]

theorem fix_apply (i : I) (p : Poly I A K) :
    fixBlock i p = ∑ a : A, X (i,a) * bind₁ (pin i a) p := rfl

theorem commute (i j : I) (p : Poly I A K) :
    fixBlock i (fixBlock j p) = fixBlock j (fixBlock i p) := by
  by_cases h : i = j
  · rw [h]
  simp only [fix_apply,map_sum,map_mul,bind₁_X_right]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have swap : bind₁ (pin i a) (bind₁ (pin j b) p) = bind₁ (pin j b) (bind₁ (pin i a) p) := by
    rw [bind₁_bind₁,bind₁_bind₁]
    congr 2
    funext v
    by_cases hi : v.1 = i
    · simp [pin,hi,h,apply_ite]
    by_cases hj : v.1 = j
    · simp [pin,hj,Ne.symm h,apply_ite]
    simp [pin,hj,hi]
  rw [swap]
  simp only [pin,ite_eq_right h,ite_eq_right (Ne.symm h)]
  ring

theorem unit_fix (i : I) (p : Poly I A K) (z : I → A) :
    eval (unit z) (fixBlock i p) = eval (unit z) p := by
  rw [fix_apply,map_sum,sum_eq_single_of_mem (z i) (mem_univ _)]
  · rw [map_mul,eval_X,unit,ite_eq_left rfl,one_mul]
    have e : (eval (unit z)).comp (bind₁ (pin i (z i))).toRingHom = (eval (unit z) : Poly I A K →+* K) := by
      ext x
      · simp
      · by_cases h : x.1 = i <;> simp [pin,unit,h,apply_ite]
    exact DFunLike.congr_fun e p
  · intro a _ ne
    simp [unit,Ne.symm ne]

theorem full_read (l : List I) (p : Poly I A K) (z : I → A) :
    eval (unit z) (full fixBlock l p) = eval (unit z) p := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (unit_fix i _ z).trans ih

theorem fix_cost {p : Poly I A K} {s : ℕ} (h : Formula p s) (i : I) :
    Formula (fixBlock i p) (Fintype.card A * (s+2)) := by
  obtain ⟨d,t,c⟩ := h
  rw [fix_apply,← card_univ]
  exact Formula.sum (s := s+1) _ _ fun a _ =>
    ⟨_,Tree.mul (.leaf (.inr ⟨_,rfl⟩)) (t.project (pin_simple i a)),by omega⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.BlockRead
