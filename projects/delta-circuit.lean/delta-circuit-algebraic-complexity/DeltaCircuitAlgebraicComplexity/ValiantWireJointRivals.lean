import DeltaCircuitAlgebraicComplexity.ValiantWireMotionPivots

/-! A whole family of alternative orientations can be tested against
one and the same quotient. Each response is computed only from
the remaining products of the original equality decomposition. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

namespace Motion

def drift (e : E) (M : Fin w → Fin w → K) (F : Table E K w) :=
  shift false e M F - shift true e (flip M) F

def rivals (a : I → Ends E Bool) (o : Input E w) (u v : I → Table E K w)
    (i : I) (e : E) (M : Fin w → Fin w → K) :=
  ∑ j ∈ univ.erase i, drift e M (piece (a j) o (u j) (v j))

omit [Fintype E] in
theorem recover (i : I) (e : E) (M : Fin w → Fin w → K)
    (total : ∀ z, agree K z = ∑ j, piece (a j) o (u j) (v j) z) :
    piece (a i) o (u i) (v i) + rivals a o u v i e M =
      move e M (piece (a i) o (u i) (v i)) := by
  let F := fun j => piece (a j) o (u j) (v j)
  have balance : ∑ j, drift e M (F j) = 0 := by
    have h := Motion.total e M F total
    have eq : agree K = ∑ j, F j := by funext z; rw [Finset.sum_apply]; exact total z
    rw [eq] at h
    simp only [move,sum_add_distrib,sum_sub_distrib] at h
    unfold drift
    rw [sum_sub_distrib,sub_eq_zero]
    apply add_left_cancel (a := ∑ j, F j)
    have tmp := congrArg (fun z => z + ∑ j, shift false e M (F j)) h
    exact tmp.trans (by abel)
  rw [← sum_erase_add _ _ (mem_univ i)] at balance
  have neg : rivals a o u v i e M = - drift e M (F i) := eq_neg_of_add_eq_zero_left balance
  rw [neg]
  unfold F drift move
  abel

end Motion
open Motion

theorem Preferred.joint_rivals (h : Preferred penalty m o a u v)
    (S : Finset I) (side : I → Bool)
    (e : ↥S → E) (b d : ↥S → Fin w → K)
    (back : ∀ i : ↥S, e i ∈ backwards (a i))
    (line : ∀ i : ↥S, along (e i) (b i) (piece (a i) o (u i) (v i)))
    (norm : ∀ i, ∑ t, d i t * b i t = 1) :
    LinearIndependent K (fun i : ↥S => (outside S o a u v side).mkQ
      (rivals a o u v i (e i) (dyad (b i) (d i)))) := by
  let dir := fun j => if j ∈ S then true else side j
  have eq : outside S o a u v side = outside S o a u v dir := by
    have same : partners o a u v (univ \ S) side = partners o a u v (univ \ S) dir := by
      apply LinearMap.ext
      intro g
      change (∑ j ∈ univ \ S, replace (a j) o (u j) (v j) (side j) (g j)) = _
      apply Finset.sum_congr rfl
      intro j hj
      simp [dir,(mem_sdiff.mp hj).2]
    exact congrArg LinearMap.range same
  rw [eq]
  apply h.pivots S dir (fun i => straight (a i) {e i})
  · intro i
    rw [straight_width]
    exact h.wide i
  · intro i
    have gain := straight_gain (a i) {e i} (singleton_subset_iff.mpr (back i))
    rw [card_singleton] at gain
    omega
  · intro i
    have id := recover i.val (e i) (dyad (b i) (d i)) h.total
    rw [move,fixed (line i) (norm i),sub_self,zero_add] at id
    rw [show dir i.val = true from ite_eq_left i.property,eq_sub_iff_add_eq'.mpr id]
    have mem := shift_partner (c := a i) (o := o) (U := u i) (V := v i)
      true (e i) (flip (dyad (b i) (d i)))
    have endpt : Dual.read true (e i) (a i) = false := (mem_filter.mp (back i)).2.2
    rw [endpt] at mem
    exact Submodule.sub_mem _ mem (in_partner true)
  · intro i
    rw [recover _ _ _ h.total]
    exact turned (back i) (line i) (norm i)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
