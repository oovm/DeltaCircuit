import DeltaCircuitAlgebraicComplexity.ValiantWireSupport

/-! For each principal subarray of one cut, choose which side to leave
free separately. The same test normalizes the diagonal, ignores outside
partners, and reads identical rows on the chosen subarray. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

def outside (S : Finset I) (o : Input E w) (a : I → Ends E Bool)
    (u v : I → Table E K w) (side : I → Bool) :=
  LinearMap.range (partners o a u v (univ \ S) side)

theorem Least.minor_test (h : Least m o a u v) (S T : Finset I) (sub : T ⊆ S)
    (same : ∀ i ∈ S, ∀ j ∈ S, a i = a j) (ne : T.Nonempty) (side : I → Bool) :
    ∃ (φ : Table E K w →ₗ[K] K) (d : I → K),
      (∑ j ∈ T, d j) = 1 ∧ outside S o a u v side ≤ LinearMap.ker φ ∧
      ∀ i ∈ T, ∀ j ∈ S, φ (piece (a i) o (u i) (v j)) = if j ∈ T then d j else 0 := by
  obtain ⟨p,hp⟩ := ne
  let c := fun j => if j ∈ T then (1 : K) else 0
  let s := fun j => if j ∈ S then decide (j ∉ T) else side j
  have support (j) (diff : a j ≠ a p) : c j = 0 :=
    ite_eq_right fun hj => diff (same j (sub hj) p (sub hp))
  have opt := h.rotate p c support
  obtain ⟨φ,t⟩ := opt.private_test p s
  let d := fun j => φ (piece (a p) o (u p) (v j))
  have right : rotateRight p c v p = ∑ j ∈ T, v j := by
    rw [rotateRight,ite_eq_left rfl,← add_sum_erase _ v hp]
    congr 1
    rw [← sum_subset (show T.erase p ⊆ univ.erase p from erase_subset_erase _ (subset_univ _))
      (f := fun j => c j • v j) (by
        intro j hj off
        have miss : j ∉ T := fun mem => off (mem_erase.mpr ⟨(mem_erase.mp hj).1,mem⟩)
        simp [c,miss])]
    exact sum_congr rfl fun j hj => by simp [c,(mem_erase.mp hj).2]
  have val := opt.detect t
  rw [rotateLeft,ite_eq_left rfl,right] at val
  have split : piece (a p) o (u p) (∑ j ∈ T, v j) =
      ∑ j ∈ T, piece (a p) o (u p) (v j) := by
    funext z
    simp [piece,Finset.sum_apply,mul_sum]
  rw [split,map_sum] at val
  refine ⟨φ,d,val,?_,?_⟩
  · rintro _ ⟨f,rfl⟩
    apply LinearMap.mem_ker.mpr
    change φ (∑ j ∈ univ \ S, replace (a j) o (u j) (v j) (side j) (f j)) = 0
    rw [map_sum]
    refine sum_eq_zero fun j hj => ?_
    have out := (mem_sdiff.mp hj).2
    have away : j ≠ p := fun e => out (e.symm ▸ sub hp)
    have miss : j ∉ T := fun x => out (sub x)
    simpa [s,out,rotateLeft,rotateRight,away,c,miss] using t.kill j away (f j)
  · intro i hi j hj
    have ai := same i (sub hi) p (sub hp)
    rw [ai,rotated_read t (show c p = 1 by simp [c,hp]) i
      (by simp [s,sub hi,hi]) ai (v j),show c i = 1 by simp [c,hi],one_mul]
    split
    · rfl
    · rename_i miss
      have away : j ≠ p := fun e => miss (e.symm ▸ hp)
      have kill := t.kill j away (u p)
      simpa [replace,s,hj,miss,rotateRight,away,same j hj p (sub hp)] using kill

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
