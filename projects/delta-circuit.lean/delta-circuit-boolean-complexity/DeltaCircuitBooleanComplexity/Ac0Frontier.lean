import DeltaCircuitBooleanComplexity.Ac0Formula
import DeltaCircuitBooleanComplexity.SwitchingSubcube

namespace DeltaCircuit.BooleanComplexity

variable {n m w k : Nat}

theorem Switchable.neg {f : BooleanFn m} (h : Switchable w f) :
    Switchable w (fun x => !f x) := by
  rcases h with h | h
  · exact Or.inr (by simpa only [Bool.not_not] using h)
  · exact Or.inl h

namespace Ac0Formula

/- Each occurrence is charged once, independently of how many terms its
decision tree generates. Repeated equal subformulas may be identified later. -/
mutual
  def sites : Ac0Formula n → List (Ac0Formula n)
    | .input i => [.input i]
    | .not f => .not f :: f.sites
    | .and fs => .and fs :: sitesList fs
    | .or fs => .or fs :: sitesList fs
  def sitesList : List (Ac0Formula n) → List (Ac0Formula n)
    | [] => []
    | f :: fs => f.sites ++ sitesList fs
end

theorem mem_sites (f : Ac0Formula n) : f ∈ f.sites := by cases f <;> simp [sites]

theorem length_sites (f : Ac0Formula n) : f.sites.length = f.size := by
  induction f using Ac0Formula.recOn
    (motive_2 := fun fs => (sitesList fs).length = sizeChildren fs) <;>
    simp_all [sites, sitesList, size, sizeChildren, Nat.add_comm]

/-- Depth zero includes free negations and both empty gates. -/
theorem depth_zero_tree (f : Ac0Formula n) (hw : 1 ≤ w) (h : f.depth ≤ 0) :
    HasTree w f.evaluate := by
  induction f using Ac0Formula.recOn (motive_2 := fun _ => True) with
  | input i =>
    refine ⟨.node i (.leaf false) (.leaf true), by simpa using hw, ?_⟩
    intro x
    cases hx : x i <;> simp [hx]
  | not g ih => exact (ih h).neg
  | and gs _ =>
    cases gs with
    | nil => exact ⟨.leaf true, Nat.zero_le _, fun _ => rfl⟩
    | cons => simp [depth, depthChildren] at h
  | or gs _ =>
    cases gs with
    | nil => exact ⟨.leaf false, Nat.zero_le _, fun _ => rfl⟩
    | cons => simp [depth, depthChildren] at h
  | nil => trivial
  | cons => trivial

abbrev CubeMap (m n : Nat) := (Fin m → Bool) → (Fin n → Bool)

def Below (S : List (Ac0Formula n)) (E : CubeMap m n) (k w : Nat) : Prop :=
  ∀ g ∈ S, g.depth ≤ k → HasTree w (g.evaluate ∘ E)

private def Next (S : List (Ac0Formula n)) (E : CubeMap m n) (k w : Nat) : Prop :=
  ∀ g ∈ S, g.depth ≤ k + 1 → Switchable w (g.evaluate ∘ E)

/-- When the children have shallow trees, OR concatenates their accepting
terms; AND concatenates the rejecting terms for its complement. -/
theorem switchable_sites (f : Ac0Formula n) (E : CubeMap m n)
    (low : Below f.sites E k w) :
    ∀ g ∈ f.sites, g.depth ≤ k + 1 → Switchable w (g.evaluate ∘ E) := by
  revert low
  refine Ac0Formula.recOn
    (motive_1 := fun f => Below f.sites E k w → Next f.sites E k w)
    (motive_2 := fun gs => Below (sitesList gs) E k w →
      Next (sitesList gs) E k w ∧ (depthChildren gs ≤ k + 1 →
        Narrow w (evaluateAny gs ∘ E) ∧ Narrow w (fun x => !evaluateAll gs (E x))))
    f ?_ ?_ ?_ ?_ ?_ ?_
  · intro i low g mem _
    simp only [sites, List.mem_singleton] at mem
    subst g
    exact Or.inl (low _ (mem_sites _) (Nat.zero_le _)).narrow
  · intro c ih low g mem h
    have next := ih (fun a ha => low a (List.mem_cons_of_mem _ ha))
    rcases List.mem_cons.mp mem with rfl | hg
    · exact (next c (mem_sites c) h).neg
    · exact next g hg h
  · intro gs ih low g mem h
    obtain ⟨next, gate⟩ := ih (fun a ha => low a (List.mem_cons_of_mem _ ha))
    rcases List.mem_cons.mp mem with rfl | hg
    · exact Or.inr (gate h).2
    · exact next g hg h
  · intro gs ih low g mem h
    obtain ⟨next, gate⟩ := ih (fun a ha => low a (List.mem_cons_of_mem _ ha))
    rcases List.mem_cons.mp mem with rfl | hg
    · exact Or.inl (gate h).1
    · exact next g hg h
  · intro _
    exact ⟨fun g h => (List.not_mem_nil h).elim, fun _ => ⟨Narrow.zero w, Narrow.zero w⟩⟩
  · intro c cs ih it low
    have hc : Below c.sites E k w := fun a ha => low a (List.mem_append.mpr (.inl ha))
    obtain ⟨next, gates⟩ := it (fun a ha => low a (List.mem_append.mpr (.inr ha)))
    constructor
    · intro g mem
      exact (List.mem_append.mp mem).elim (ih hc g) (next g)
    · intro h
      rw [depthChildren] at h
      have tree := hc c (mem_sites c) (by omega)
      obtain ⟨disj, conj⟩ := gates (by omega)
      refine ⟨tree.narrow.or disj, ?_⟩
      simp only [evaluateAll_cons, Bool.not_and]
      exact tree.neg.narrow.or conj

end Ac0Formula
end DeltaCircuit.BooleanComplexity
