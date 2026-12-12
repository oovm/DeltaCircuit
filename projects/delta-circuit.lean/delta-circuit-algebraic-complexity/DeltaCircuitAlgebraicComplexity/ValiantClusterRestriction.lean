import DeltaCircuitAlgebraicComplexity.ValiantClusterOrigin

/-! Restrict the scale coloring to any descendant. If an ancestor has
already stopped, the coloring is constant; otherwise it is the child's
own coloring with the original leaf offset. -/

namespace DeltaCircuit.AlgebraicComplexity.Valiant.Mixed.Profile

variable {I : Type} [DecidableEq I] {s t : Profile I}

inductive Below (t : Profile I) : Profile I → Prop
  | here : Below t t
  | left {l : Profile I} (j : ℕ) (r : Profile I) : Below t l → Below t (.node j l r)
  | right {r : Profile I} (j : ℕ) (l : Profile I) : Below t r → Below t (.node j l r)

omit [DecidableEq I] in
theorem Below.mem (h : Below t s) {i : I} (hi : i ∈ t.slots) : i ∈ s.slots := by
  induction h with
  | here => exact hi
  | left _ _ _ ih => simp [slots, ih]
  | right _ _ _ ih => simp [slots, ih]

def ConstantOn (c : I → ℕ) (t : Profile I) := ∃ v, ∀ i ∈ t.slots, c i = v

theorem Below.restrict (h : Below t s) (nd : s.slots.Nodup) (k base : ℕ) :
    ConstantOn (s.bucket k base) t ∨
      ∃ p, ∀ i ∈ t.slots, s.bucket k base i = t.bucket k p i := by
  induction h generalizing base with
  | here => exact .inr ⟨base, fun _ _ => rfl⟩
  | @left l j r hl ih =>
    by_cases small : l.leaves+r.leaves ≤ k
    · exact .inl ⟨base/k, fun i _ => by simp [bucket, small]⟩
    rw [slots] at nd
    have eq (i : I) (hi : i ∈ t.slots) :
        bucket k base (.node j l r) i = l.bucket k base i := by
      simp [bucket, small, hl.mem hi]
    rcases ih (List.nodup_append.mp nd).1 base with ⟨v,hv⟩ | ⟨p,hp⟩
    · exact .inl ⟨v, fun i hi => (eq i hi).trans (hv i hi)⟩
    · exact .inr ⟨p, fun i hi => (eq i hi).trans (hp i hi)⟩
  | @right r j l hr ih =>
    by_cases small : l.leaves+r.leaves ≤ k
    · exact .inl ⟨base/k, fun i _ => by simp [bucket, small]⟩
    rw [slots] at nd
    have parts := List.nodup_append.mp nd
    have eq (i : I) (hi : i ∈ t.slots) :
        bucket k base (.node j l r) i = r.bucket k (base+l.leaves) i := by
      have no : i ∉ l.slots := fun h => parts.2.2 i h i (hr.mem hi) rfl
      simp [bucket, small, no]
    rcases ih parts.2.1 (base+l.leaves) with ⟨v,hv⟩ | ⟨p,hp⟩
    · exact .inl ⟨v, fun i hi => (eq i hi).trans (hv i hi)⟩
    · exact .inr ⟨p, fun i hi => (eq i hi).trans (hp i hi)⟩

theorem Below.small (h : Below t s) (nd : s.slots.Nodup) {k : ℕ}
    (le : t.leaves ≤ k) (base : ℕ) : ConstantOn (s.bucket k base) t := by
  rcases h.restrict nd k base with done | ⟨p, hp⟩
  · exact done
  refine ⟨p/k, fun i hi => (hp i hi).trans ?_⟩
  cases t with
  | tip => rfl
  | node =>
    rw [leaves] at le
    rw [bucket, ite_eq_left le]

end DeltaCircuit.AlgebraicComplexity.Valiant.Mixed.Profile
