import DeltaCircuitAlgebraicComplexity.ValiantSweepChoiceRebuild

/-! Peel off one label at a time. The final leaf handles the default
label, so an alphabet of L labels requires L leaves, not a full tree. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep.ChoiceTree
open Finset Live
open scoped Classical

variable {B : Type} {P R : Side → Prop} {T : ChoiceTree}

theorem accepts_mono (ok : accepts P T) (imp : ∀ e, P e → R e) : accepts R T := by
  induction T with
  | leaf => trivial
  | fork e l r il ir =>
    rw [accepts] at ok
    exact ⟨imp e ok.1,il ok.2.1,ir ok.2.2⟩

theorem label_tree_aux (p : ℕ → B) (c : Side) (b : B)
    (allowed : ∀ u : B → Bool, P (u ∘ p)) (S : Finset B) :
    ∃ T : ChoiceTree, T.leaves = S.card + 1 ∧ accepts P T ∧
      ∀ u : B → Bool, directions c T
        (fun i => c i ^^ (if p i ∈ S then u (p i) else u b)) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨leaf,rfl,by trivial,fun u => ?_⟩
    cases h : u b with
    | false => exact .inl (by funext i; simp)
    | true => exact .inr (by funext i; simp)
  | @insert x S hx ih =>
    obtain ⟨T,size,ok,all⟩ := ih
    let a := fun y => decide (y = x)
    refine ⟨fork (a ∘ p) T leaf,?_,⟨allowed a,ok,by trivial⟩,fun u => ?_⟩
    · rw [leaves,size,leaves,card_insert_of_notMem hx]
    have last : directions c leaf (fun i => c i ^^ u x) := by
      cases h : u x with
      | false => exact .inl (by funext i; simp)
      | true => exact .inr (by funext i; simp)
    refine ⟨_,_,all u,last,?_⟩
    funext i
    by_cases eq : p i = x <;> simp [a,eq]

theorem label_tree [Fintype B] (p : ℕ → B) (c : Side)
    (allowed : ∀ u : B → Bool, P (u ∘ p)) :
    ∃ T : ChoiceTree, T.leaves = Fintype.card B ∧ accepts P T ∧
      ∀ u : B → Bool, directions c T (turnCut c (u ∘ p)) := by
  obtain ⟨T,size,ok,all⟩ := label_tree_aux p c (p 0) allowed (univ.erase (p 0))
  refine ⟨T,?_,ok,fun u => ?_⟩
  · rw [size,card_erase_add_one (mem_univ _),card_univ]
  have eq : turnCut c (u ∘ p) =
      fun i => c i ^^ (if p i ∈ univ.erase (p 0) then u (p i) else u (p 0)) := by
    funext i
    by_cases h : p i = p 0 <;> simp [turnCut,h]
  rw [eq]
  exact all u

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep.ChoiceTree
