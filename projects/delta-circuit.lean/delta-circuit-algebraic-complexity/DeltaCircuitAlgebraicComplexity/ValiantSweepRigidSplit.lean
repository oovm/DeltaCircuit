import DeltaCircuitAlgebraicComplexity.ValiantSweepRigidAtoms

/-! No proper nonempty part of the selected relation can cancel
on all wrong inputs. Apply this also to a pair of partners: some
outside summand must respond on the very same input. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J Q K : Type} [Field K] [Fintype J] {d n : ℕ}
  {g : J → Ports Q d → K} {v : J → K} {p i j k : J}

theorem rigid_subtotal (rigid : Rigid g Off ∅ 0 p v)
    (S : Finset J) (inside : j ∈ S) (outside : i ∉ S) (vi : v i ≠ 0) (vj : v j ≠ 0) :
    ∃ z, Off z ∧ subtotal (scaleAtoms g v) S z ≠ 0 ∧
      subtotal (scaleAtoms g v) (univ \ S) z ≠ 0 := by
  let u := fun t => if t ∈ S then v t else 0
  have localSum (z) : combine g u z = subtotal (scaleAtoms g v) S z := by
    unfold combine subtotal
    have restrict : (∑ t ∈ S, u t * g t z) = ∑ t, u t * g t z :=
      sum_subset (subset_univ S) (fun t _ h => by simp [u,h])
    rw [← restrict]
    exact sum_congr rfl (fun t ht => by simp [u,ht,scaleAtoms])
  have hit : ∃ z, Off z ∧ combine g u z ≠ 0 := by
    by_contra! all
    have eq := rigid.2.2 ∅ (by simp) u (fun z bad _ => all z bad)
      (fun t zero => by simp [u,zero])
    have z : u p * v i = 0 := (eq i).symm.trans (by simp [u,outside])
    have up := (mul_eq_zero.mp z).resolve_right vi
    have vanish := eq j
    rw [up,zero_mul] at vanish
    exact vj (by simpa [u,inside] using vanish)
  obtain ⟨z,bad,nz⟩ := hit
  rw [localSum] at nz
  refine ⟨z,bad,nz,fun rest => nz ?_⟩
  have total : ∑ t, scaleAtoms g v t z = 0 := rigid.2.1 z bad (notMem_empty _)
  rw [← sum_sdiff (subset_univ S)] at total
  unfold subtotal at rest
  rw [rest,zero_add] at total
  exact total

theorem rigid_partner_escape (rigid : Rigid g Off ∅ 0 p v)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (vi : v i ≠ 0) (vj : v j ≠ 0) :
    ∃ z, Off z ∧ scaleAtoms g v j z + scaleAtoms g v k z ≠ 0 ∧
      ∃ l, l ≠ j ∧ l ≠ k ∧ scaleAtoms g v l z ≠ 0 := by
  obtain ⟨z,bad,nz,other⟩ := rigid_subtotal rigid {j,k} (by simp) (by simp [ij,ik]) vi vj
  obtain ⟨l,hl,live⟩ := exists_ne_zero_of_sum_ne_zero other
  have out := (mem_sdiff.mp hl).2
  simp only [mem_insert,mem_singleton,not_or] at out
  exact ⟨z,bad,by simpa [subtotal,jk] using nz,l,out.1,out.2,live⟩

omit [Fintype J] in
theorem high_weights {c : Side} {L T : Ports Q d → Prop}
    (high : BoxHigh (boxRow (scaleAtoms g v) i c L T j) n) :
    v i ≠ 0 ∧ v j ≠ 0 := by
  have nz : boxRow (scaleAtoms g v) i c L T j ≠ fun _ _ => 0 := by
    intro zero
    rw [zero] at high
    exact (Nat.not_lt_zero n) (high 0 Separated.zero)
  constructor <;> intro h <;> apply nz <;> funext x y <;> simp [boxRow,masked,scaleAtoms,h]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
