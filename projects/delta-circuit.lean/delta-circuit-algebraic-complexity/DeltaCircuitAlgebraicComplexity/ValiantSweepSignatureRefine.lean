import DeltaCircuitAlgebraicComplexity.ValiantSweepSignatureCover

/-! Replacing each leaf by the next test preserves both original
sets of orientations. The leaf counts multiply. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live ChoiceTree
open scoped Classical

variable {I : Type} {P : Side → Prop} {c v : Side} {T U : ChoiceTree}

def refineTree : ChoiceTree → ChoiceTree → ChoiceTree
  | leaf, u => u
  | fork e l r, u => fork e (refineTree l u) (refineTree r u)

theorem refine_size (t u : ChoiceTree) : (refineTree t u).leaves = t.leaves * u.leaves := by
  induction t with
  | leaf => simp [leaves,refineTree]
  | fork e l r hl hr => simp only [refineTree,leaves,hl,hr,add_mul]

theorem refine_accepts (left : accepts P T) (right : accepts P U) :
    accepts P (refineTree T U) := by
  induction T with
  | leaf => exact right
  | fork e l r hl hr =>
    rw [accepts] at left
    exact ⟨left.1,hl left.2.1,hr left.2.2⟩

theorem refine_first (h : directions c T v) (u : ChoiceTree) :
    directions c (refineTree T u) v := by
  induction T generalizing v with
  | leaf =>
    rcases h with rfl | rfl
    · exact base _ _
    change directions c u (fun i => !(c i))
    induction u with
    | leaf => exact .inr rfl
    | fork e l r hl hr => exact ⟨_,_,hl,hr,by funext i; simp⟩
  | fork e l r hl hr =>
    rw [directions] at h
    obtain ⟨x,y,hx,hy,rfl⟩ := h
    exact ⟨_,_,hl hx,hr hy,rfl⟩

theorem refine_second (t : ChoiceTree) (h : directions c U v) :
    directions c (refineTree t U) v := by
  induction t with
  | leaf => exact h
  | fork e l r hl hr => exact ⟨v,v,hl,hr,by funext i; simp⟩

theorem joint_tree (S : Finset I) (t : I → ChoiceTree) (ok : ∀ i ∈ S, accepts P (t i)) :
    ∃ u : ChoiceTree, u.leaves = ∏ i ∈ S, (t i).leaves ∧ accepts P u ∧
      ∀ i ∈ S, ∀ c v, directions c (t i) v → directions c u v := by
  induction S using Finset.induction_on with
  | empty => exact ⟨leaf,by simp [leaves],trivial,by simp⟩
  | @insert i S fresh ih =>
    obtain ⟨u,size,good,all⟩ := ih (fun j hj => ok j (mem_insert_of_mem hj))
    refine ⟨refineTree (t i) u,by rw [refine_size,size,prod_insert fresh],
      refine_accepts (ok _ (mem_insert_self ..)) good,fun j hj c v hv => ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact refine_first hv _
    exact refine_second _ (all j hj c v hv)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
