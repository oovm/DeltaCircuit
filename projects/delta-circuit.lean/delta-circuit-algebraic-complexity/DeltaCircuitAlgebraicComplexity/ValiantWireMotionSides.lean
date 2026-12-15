import DeltaCircuitAlgebraicComplexity.ValiantWireMotion

/-! A term which cannot follow the motion must split the wire,
and neither endpoint can merely rescale the original table. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Motion
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E : Type} [Field K] {w : ℕ} {e : E} {c : Ends E Bool}
  {o : Input E w} {U V : Table E K w} {M : Fin w → Fin w → K}

def partner (c : Ends E Bool) (o : Input E w) (U V : Table E K w) (b : Bool) :
    Table E K w →ₗ[K] Table E K w where
  toFun := replace c o U V b
  map_add' f g := by funext z; cases b <;> simp [replace,piece,add_mul,mul_add]
  map_smul' t f := by funext z; cases b <;> simp [replace,piece,mul_assoc,mul_left_comm]

theorem in_partner (b : Bool) : piece c o U V ∈ LinearMap.range (partner c o U V b) := by
  cases b
  · exact ⟨V,rfl⟩
  · exact ⟨U,rfl⟩

theorem shift_partner (s : Bool) (e : E) (M : Fin w → Fin w → K) :
    shift s e M (piece c o U V) ∈ LinearMap.range (partner c o U V (!Dual.read s e c)) := by
  cases h : Dual.read s e c
  · refine ⟨shift s e M U,?_⟩
    change piece c o (shift s e M U) V = _
    funext z
    have left (t : Fin w) : splice c (edit s e z t) o = edit s e (splice c z o) t := by
      simp only [edit_cut,h,Bool.false_eq_true,↓reduceIte]
    have right (t : Fin w) : splice c o (edit s e z t) = splice c o z := by
      cases s <;> apply Prod.ext <;> funext j <;> by_cases hj : j = e
      all_goals first | solve | subst j; simp [Dual.read] at h; simp [edit,splice,h]
                      | solve | simp [edit,splice,hj]
    simp only [piece,shift,left,right,read_cut,h,Bool.false_eq_true,↓reduceIte,sum_mul,mul_assoc]
  · refine ⟨shift s e M V,?_⟩
    change piece c o U (shift s e M V) = _
    funext z
    have left (t : Fin w) : splice c (edit s e z t) o = splice c z o := by
      cases s <;> apply Prod.ext <;> funext j <;> by_cases hj : j = e
      all_goals first | solve | subst j; simp [Dual.read] at h; simp [edit,splice,h]
                      | solve | simp [edit,splice,hj]
    have right (t : Fin w) : splice c o (edit s e z t) = edit s e (splice c o z) t := by
      simp only [edit_cut,h,↓reduceIte]
    simp only [piece,shift,left,right,read_cut,h,↓reduceIte,mul_sum]
    exact sum_congr rfl fun t _ => mul_left_comm _ _ _

theorem repair_of_mem {b : Bool}
    (mem : move e M (piece c o U V) ∈ LinearMap.range (partner c o U V b)) :
    Repair e M c o U V := by
  obtain ⟨f,eq⟩ := mem
  exact ⟨b,f,eq.symm⟩

def Changes (s : Bool) (e : E) (M : Fin w → Fin w → K) (F : Table E K w) :=
  ∀ t : K, shift s e M F ≠ t • F

theorem active (fail : ¬ Repair e M c o U V) :
    c.1 e ≠ c.2 e ∧ Changes false e M (piece c o U V) ∧
      Changes true e (flip M) (piece c o U V) := by
  have l := shift_partner (c := c) (o := o) (U := U) (V := V) false e M
  have r := shift_partner (c := c) (o := o) (U := U) (V := V) true e (flip M)
  simp only [Dual.read,Bool.false_eq_true,↓reduceIte] at l r
  refine ⟨fun eq => fail ?_,fun t eq => fail ?_,fun t eq => fail ?_⟩
  · rw [eq] at l
    exact repair_of_mem (Submodule.add_mem _ (Submodule.sub_mem _ (in_partner _) l) r)
  · apply repair_of_mem (b := !c.2 e)
    rw [move,eq]
    exact Submodule.add_mem _ (Submodule.sub_mem _ (in_partner _)
      (Submodule.smul_mem _ t (in_partner _))) r
  · apply repair_of_mem (b := !c.1 e)
    rw [move,eq]
    exact Submodule.add_mem _ (Submodule.sub_mem _ (in_partner _) l)
      (Submodule.smul_mem _ t (in_partner _))

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Motion
