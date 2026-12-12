import DeltaCircuitInteractive.PCPTranscript
import DeltaCircuitInteractive.PCPConstraints

namespace DeltaCircuit.Interactive.PCP

variable {A X R : Type} {q : ℕ}

namespace Transcripts

variable {f : (A → Bool) → Bool} (T : Transcripts A q f)

/-- Rejecting and unreachable labels contribute no local answer.
A realized accepting label has exactly one pattern on its queried addresses. -/
theorem path_exists (l : ↥T.labels) :
    ∃ C : Constraint A q,
      (∀ z, C.holds z = true ↔ T.hist z = l.val ∧ f z = true) ∧
      ∀ a b, C.check a = true → C.check b = true → a = b := by
  classical
  by_cases live : ∃ w, T.hist w = l.val ∧ f w = true
  · obtain ⟨w, hw, ok⟩ := live
    obtain ⟨S, small, eq⟩ := T.fiber w
    refine ⟨⟨S, small, fun a => decide (a = fun i => w i.val)⟩, ?_, ?_⟩
    · intro z
      change decide ((fun i : ↥S => z i.val) = fun i => w i.val) = true ↔ _
      rw [decide_eq_true_eq, ← hw]
      constructor
      · intro h
        have hit := (eq z).mpr (fun i hi => congrFun h ⟨i, hi⟩)
        exact ⟨hit, (T.decides z w hit).trans ok⟩
      · exact fun h => funext fun i => (eq z).mp h.1 i.val i.property
    · intro a b ha hb
      exact (of_decide_eq_true ha).trans (of_decide_eq_true hb).symm
  · refine ⟨⟨∅, by simp, fun _ => false⟩, ?_, ?_⟩
    · intro z
      exact iff_of_false Bool.false_ne_true (fun hit => live ⟨z, hit⟩)
    · exact fun _ _ ha => (Bool.false_ne_true ha).elim

noncomputable def clause (l : ↥T.labels) : Constraint A q := (T.path_exists l).choose

theorem clause_iff (l : ↥T.labels) (z : A → Bool) :
    (T.clause l).holds z = true ↔ T.hist z = l.val ∧ f z = true :=
  (T.path_exists l).choose_spec.1 z

theorem unique_answer (l : ↥T.labels) :
    ∀ a b, (T.clause l).check a = true → (T.clause l).check b = true → a = b :=
  (T.path_exists l).choose_spec.2

end Transcripts

namespace Verifier

variable (V : Verifier X A R q) (x : X)

abbrev PathIndex := Σ r : R, ↥(V.transcripts x r).labels

noncomputable def paths : Instance A (V.PathIndex x) q :=
  fun p => (V.transcripts x p.1).clause p.2

theorem paths_iff (p : V.PathIndex x) (w : A → Bool) :
    (V.paths x p).holds w = true ↔
      (V.transcripts x p.1).hist w = p.2.val ∧ V.accept x p.1 w = true :=
  (V.transcripts x p.1).clause_iff p.2 w

end Verifier

end DeltaCircuit.Interactive.PCP
