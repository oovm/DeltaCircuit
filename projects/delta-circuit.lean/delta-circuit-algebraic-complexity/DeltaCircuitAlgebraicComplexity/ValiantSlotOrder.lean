import DeltaCircuitAlgebraicComplexity.ValiantProfileCount

/-! An ordered split preserves occurrences, not merely cardinality. -/

namespace DeltaCircuit.AlgebraicComplexity.Valiant.Mixed

variable {I : Type}

def Profile.slots : Profile I → List I
  | .tip i => [i]
  | .node _ a b => a.slots ++ b.slots

theorem fork_perm (l : List I) (z : Parts I) (mem : z ∈ forks l) :
    (z.1 ++ z.2).Perm l := by
  induction l generalizing z with
  | nil => simp [forks] at mem
  | cons i l ih =>
    rw [forks] at mem
    split at mem
    · contradiction
    simp only [List.mem_cons, List.mem_append, List.mem_map] at mem
    rcases mem with rfl | rfl | (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact List.Perm.refl _
    · exact List.perm_append_comm
    · exact (ih _ hu).cons i
    · exact List.perm_middle.trans ((ih _ hu).cons i)

theorem slots_perm (h : ℕ) (l : List I) (s : Profile I) (mem : s ∈ shapes h l) :
    s.slots.Perm l := by
  induction h using Nat.strong_induction_on generalizing l s with
  | ind h ih =>
    match l with
    | [] => simp [shapes] at mem
    | [i] =>
      simp only [shapes, List.mem_singleton] at mem
      subst s
      exact List.Perm.refl _
    | i::k::is =>
      cases h with
      | zero => simp [shapes] at mem
      | succ h =>
        simp only [shapes, List.mem_flatMap, pairs, List.mem_map] at mem
        obtain ⟨j, _, z, hz, a, ha, b, hb, rfl⟩ := mem
        exact ((ih (h-j) (by omega) _ _ ha).append
          (ih (h-j) (by omega) _ _ hb)).trans (fork_perm _ z hz)

theorem slots_once {h : ℕ} {l : List I} {s : Profile I}
    (mem : s ∈ shapes h l) (nd : l.Nodup) :
    s.slots.Nodup ∧ ∀ i, i ∈ s.slots ↔ i ∈ l := by
  have perm := slots_perm h l s mem
  exact ⟨perm.nodup_iff.mpr nd, fun _ => perm.mem_iff⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Mixed
