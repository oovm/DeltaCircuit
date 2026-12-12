import DeltaCircuitInteractive.PCPConstraints

namespace DeltaCircuit.Interactive.PCP

open Finset DeltaCircuit.Probe DeltaCircuit.Budget

variable {X A R : Type} {k : ℕ}

private theorem query_list (qs : List A) :
    Run (Ask (fun i (w : A → Bool) => w i)) (fun _ => [])
      (fun w => qs.map w) qs.length := by
  induction qs with
  | nil => exact .initial
  | cons i qs ih => exact ih.extend ⟨rfl, fun _ => i, fun _ => rfl⟩

/-- Reading the fixed scope determines the predicate, even for an empty scope. -/
theorem Constraint.computes (C : Constraint A k) :
    Computes (fun i (w : A → Bool) => w i) C.holds k := by
  refine ⟨_, _, query_list C.scope.toList, (decodes_iff _ _).mpr ?_, ?_⟩
  · intro w z same
    apply congrArg C.check
    funext i
    have eq : C.scope.toList.map w = C.scope.toList.map z := same
    exact List.map_inj_left.mp eq i.val (mem_toList.mpr i.property)
  · simpa only [length_toList] using C.width

/-- A family of constraints indexed by public input and random tape
gives a verifier with a nonadaptive implementation at each tape. -/
def ofConstraints (I : X → Instance A R k) : Verifier X A R k where
  accept x r := (I x r).holds
  budget x r := (I x r).computes

theorem accepted_eq_score [Fintype R] (I : X → Instance A R k) (x : X) (w : A → Bool) :
    (ofConstraints I).accepted x w = score (I x) w := rfl

theorem verifier_roundtrip {q : ℕ} (V : Verifier X A R q) (x : X) (r : R) (w : A → Bool) :
    (ofConstraints V.constraints).accept x r w = V.accept x r w :=
  V.constraints_exact x r w

/-- Flatten adaptive queries without changing the proof, tape, or thresholds.
The price is paid only in the worst-case number of proof bits inspected. -/
theorem nonadaptive_gap [Fintype R] {q : ℕ} (V : Verifier X A R q)
    (yes no : X → Prop) (c s : ℕ) :
    ((ofConstraints V.constraints).Complete yes c ∧
      (ofConstraints V.constraints).Sound no s) ↔ (V.Complete yes c ∧ V.Sound no s) := by
  simp only [Verifier.Complete, Verifier.Sound, accepted_eq_score, Verifier.score_eq]

end DeltaCircuit.Interactive.PCP
