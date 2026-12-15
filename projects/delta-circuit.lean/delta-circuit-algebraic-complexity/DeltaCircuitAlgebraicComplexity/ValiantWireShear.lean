import DeltaCircuitAlgebraicComplexity.ValiantWireResponseKernel

/-! Change many right factors at once by borrowing from the complement.
Each donor keeps its entire right factor, including all hidden inputs. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

namespace Shear

def Admissible (S : Finset I) (a : I → Ends E Bool) (C : I → I → K) : Prop :=
  ∀ i ∈ S, ∀ j ∉ S, a j ≠ a i → C i j = 0

def left (S : Finset I) (C : I → I → K) (u : I → Table E K w) (j : I) :=
  if j ∈ S then u j else u j + ∑ i ∈ S, C i j • u i

def right (S : Finset I) (C : I → I → K) (v : I → Table E K w) (i : I) :=
  if i ∈ S then v i - ∑ j ∈ univ \ S, C i j • v j else v i

omit [Fintype E] in
theorem total (S : Finset I) (C : I → I → K) (ok : Admissible S a C) (z : Input E w) :
    (∑ i, piece (a i) o (left S C u i) (right S C v i) z) =
    ∑ i, piece (a i) o (u i) (v i) z := by
  let P i := piece (a i) o (u i) (v i) z
  let Q i := piece (a i) o (left S C u i) (right S C v i) z
  let D i j := C i j * piece (a i) o (u i) (v j) z
  have hit (i) (hi : i ∈ S) : Q i = P i - ∑ j ∈ univ \ S, D i j := by
    simp only [P,Q,D,left,right,hi,↓reduceIte,piece,Pi.sub_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,mul_sub,mul_sum]
    exact congrArg (_ - ·) (sum_congr rfl fun j _ => mul_left_comm _ _ _)
  have donor (j) (hj : j ∈ univ \ S) : Q j = P j + ∑ i ∈ S, D i j := by
    have out := (mem_sdiff.mp hj).2
    simp only [P,Q,left,right,out,↓reduceIte,piece,Pi.add_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,add_mul,sum_mul]
    refine congrArg (P j + ·) ?_
    apply sum_congr rfl
    intro i hi
    by_cases eq : a j = a i
    · simp [D,piece,eq,mul_assoc]
    · simp [D,ok i hi j out eq]
  change (∑ i, Q i) = ∑ i, P i
  rw [← sum_sdiff (subset_univ S),sum_congr rfl donor,sum_congr rfl hit,
    sum_add_distrib,sum_sub_distrib,← sum_sdiff (subset_univ S)]
  rw [sum_comm]
  abel

end Shear

theorem Preferred.shear (h : Preferred cost m o a u v) (S : Finset I)
    (C : I → I → K) (ok : Shear.Admissible S a C) :
    Preferred cost m o a (Shear.left S C u) (Shear.right S C v) :=
  ⟨⟨h.wide,fun z => (h.total z).trans (Shear.total S C ok z).symm,h.minimal⟩,h.best⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
