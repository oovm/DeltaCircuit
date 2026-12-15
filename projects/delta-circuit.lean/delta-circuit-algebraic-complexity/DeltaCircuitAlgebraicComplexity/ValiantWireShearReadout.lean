import DeltaCircuitAlgebraicComplexity.ValiantWireDefectBasis

/-! Keep every outside right factor. The detected changes can then
be measured on the original products, before the basis change. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

namespace Shear

omit [Fintype E] in
theorem same_outside (S : Finset I) (C : I → I → K) :
    outside S o a (left S C u) (right S C v) (fun _ => true) =
      outside S o a u v (fun _ => true) := by
  apply congrArg LinearMap.range
  apply LinearMap.ext
  intro f
  change (∑ j ∈ univ \ S, piece (a j) o (f j) (right S C v j)) = _
  exact sum_congr rfl fun j hj => by simp [right,(mem_sdiff.mp hj).2,replace]

omit [Fintype E] in
theorem same_readout (S : Finset I) (C : I → I → K) (ok : Admissible S a C)
    (i : ↥S) (L : Table E K w) :
    (outside S o a u v (fun _ => true)).mkQ (piece (a i) o L (right S C v i)) =
      (outside S o a u v (fun _ => true)).mkQ (piece (a i) o L (v i)) := by
  let W := outside S o a u v (fun _ => true)
  let F j := C i j • piece (a i) o L (v j)
  have mem : ∑ j ∈ univ \ S, F j ∈ W := by
    refine Submodule.sum_mem W fun j hj => ?_
    have out := (mem_sdiff.mp hj).2
    by_cases same : a j = a i
    · unfold F
      rw [← same]
      exact W.smul_mem _ (outside_partner out (fun _ => true) ⟨L,rfl⟩)
    · simp [F,ok i i.property j out same]
  have diff : piece (a i) o L (v i) - piece (a i) o L (right S C v i) =
      ∑ j ∈ univ \ S, F j := by
    funext z
    simp only [right,i.property,↓reduceIte,piece,Pi.sub_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,F,mul_sub,sub_sub_cancel,mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [← map_sub,diff]
  exact (Submodule.Quotient.mk_eq_zero W).mpr mem

def changeLeft (e : E) (M : Fin w → Fin w → K) (U : Table E K w) :=
  shift true e (flip M) U - U

theorem readout {c : Ends E Bool} {e : E} (back : e ∈ backwards c)
    (M : Fin w → Fin w → K) (U V : Table E K w) :
    piece c o U V + piece c o (changeLeft e M U) V =
      shift true e (flip M) (piece c o U V) := by
  have r := (mem_filter.mp back).2.2
  have h : Dual.read true e c = false := r
  funext z
  have leftEq (t : Fin w) : splice c (edit true e z t) o = edit true e (splice c z o) t := by
    simp only [edit_cut,h,Bool.false_eq_true,↓reduceIte]
  have rightEq (t : Fin w) : splice c o (edit true e z t) = splice c o z := by
    apply Prod.ext <;> funext j <;> by_cases hj : j = e <;> simp [edit,splice,hj,r]
  simp only [piece,Pi.add_apply,changeLeft,Pi.sub_apply,sub_mul,add_sub_cancel,
    shift,leftEq,rightEq,read_cut,h,Bool.false_eq_true,↓reduceIte,sum_mul,mul_assoc]

end Shear
end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
