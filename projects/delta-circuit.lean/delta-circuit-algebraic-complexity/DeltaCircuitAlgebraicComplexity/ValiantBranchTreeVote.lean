import DeltaCircuitAlgebraicComplexity.ValiantBranchTreeSignal

/-! Iterated majority forces an unbounded number of crossings, regardless of vertex order. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset Fork
open scoped Classical

variable {t : Shape} {m : ℕ}

theorem Signal.at_top (s : Signal t m) (x : Vertex t → Bool) (e : count t x = 0) :
    s.vote x = x (top t) :=
  (congrArg s.vote (constant_of_zero t x e)).trans (s.constant _)

theorem Signal.inside (s : Signal t m) {V : Type} {x y : V → Bool} {i : V}
    (e : ∀ j, j ≠ i → x j = y j) (f : Vertex t → V) (inj : Function.Injective f)
    (ne : s.vote (x ∘ f) ≠ s.vote (y ∘ f)) : m ≤ count t (x ∘ f) := by
  by_cases h : ∃ k, f k = i
  · obtain ⟨k,rfl⟩ := h
    exact s.change _ _ k (fun j hj => e _ (inj.ne hj)) ne
  · exact (ne (congrArg s.vote (funext fun j => e _ (fun eq => h ⟨j,eq⟩)))).elim

/-- Even if the edited subtree accounts for all its required crossings, the
other two votes disagree. Equal colors on the connectors and constant
colorings on both untouched subtrees would make that impossible. -/
def Signal.step (s : Signal t m) : Signal (triple t) (m+1) where
  vote x := majority (s.vote (x ∘ first t)) (s.vote (x ∘ second t)) (s.vote (x ∘ third t))
  constant b := by simp only [Function.comp_def,s.constant]; cases b <;> rfl
  change x y i e ne := by
    have pair := copies x y i e
    have pivot := majority_pivot _ _ _ _ _ _ ne
      (pair.imp (And.imp (congrArg s.vote) (congrArg s.vote))
        (Or.imp (And.imp (congrArg s.vote) (congrArg s.vote))
          (And.imp (congrArg s.vote) (congrArg s.vote))))
    have bound : count (triple t) x =
        gap (x (top _)) (x (first t (top t))) +
        gap (x (top _)) (x (east t (top (.node t t)))) +
        (count t (x ∘ first t) +
        (gap (x (east t (top (.node t t)))) (x (second t (top t))) +
        gap (x (east t (top (.node t t)))) (x (third t (top t))) +
        (count t (x ∘ second t) + count t (x ∘ third t)))) := by
      refine (count_node (l := t) (r := .node t t) x).trans ?_
      exact congrArg (fun n => gap (x (top _)) (x (first t (top t))) +
        gap (x (top _)) (x (east t (top (.node t t)))) + (count t (x ∘ first t) + n))
        (count_node (l := t) (r := t) (x ∘ east t))
    have hit : (m ≤ count t (x ∘ first t) ∧ s.vote (x ∘ second t) ≠ s.vote (x ∘ third t)) ∨
        (m ≤ count t (x ∘ second t) ∧ s.vote (x ∘ first t) ≠ s.vote (x ∘ third t)) ∨
        (m ≤ count t (x ∘ third t) ∧ s.vote (x ∘ first t) ≠ s.vote (x ∘ second t)) := by
      rcases pivot with h | h | h
      · exact .inl ⟨s.inside e (first t) (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)) h.1,h.2⟩
      · exact .inr (.inl ⟨s.inside e (second t)
          (fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))) h.1,h.2⟩)
      · exact .inr (.inr ⟨s.inside e (third t)
          (fun _ _ h => Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))) h.1,h.2⟩)
    clear pivot
    by_contra bad
    have a := gap_zero (show gap (x (top _)) (x (first t (top t))) = 0 by omega)
    have b := gap_zero (show gap (x (top _)) (x (east t (top (.node t t)))) = 0 by omega)
    have c := gap_zero (show gap (x (east t (top (.node t t)))) (x (second t (top t))) = 0 by omega)
    have d := gap_zero (show gap (x (east t (top (.node t t)))) (x (third t (top t))) = 0 by omega)
    rcases hit with ⟨h,g⟩ | ⟨h,g⟩ | ⟨h,g⟩
    · exact g ((s.at_top _ (by omega)).trans (c.symm.trans (d.trans (s.at_top (x ∘ third t) (by omega)).symm)))
    · exact g ((s.at_top _ (by omega)).trans
        (a.symm.trans (b.trans (d.trans (s.at_top (x ∘ third t) (by omega)).symm))))
    · exact g ((s.at_top _ (by omega)).trans
        (a.symm.trans (b.trans (c.trans (s.at_top (x ∘ second t) (by omega)).symm))))

def tower : ℕ → Shape
  | 0 => .tip
  | m+1 => triple (tower m)

def towerSignal : (m : ℕ) → Signal (tower m) m
  | 0 => ⟨fun x => x (top _),fun _ => rfl,fun _ _ _ _ _ => Nat.zero_le _⟩
  | m+1 => (towerSignal m).step

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
