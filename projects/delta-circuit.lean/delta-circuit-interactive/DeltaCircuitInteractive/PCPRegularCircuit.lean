import DeltaCircuitInteractive.PCPCloudCycle
import DeltaCircuitInteractive.PCPCircuitInstance

namespace DeltaCircuit.Interactive.PCP

open Hadamard.Alphabet Hadamard.Alphabet.Cloud

namespace Hadamard.Alphabet.Cloud

variable {V R : Type} [Fintype R] [DecidableEq V] {q : ℕ} [NeZero q] {E : Instance V R q}

theorem cycle_iff (N : Numbering E) : Sat (split (cycle N)).graph ↔ Sat E := by
  refine ⟨?_, split_sat _⟩
  rintro ⟨f, hf⟩
  have step (x) : f x = f ((cycle N).route 0 x) := by
    have h := hf (x, (0 : Fin 1).succ)
    rwa [consistency, beq_iff_eq] at h
  have one (v : V) : ∃ a, ∀ x : Fiber E v, f x.val = a := by
    cases isEmpty_or_nonempty (Fiber E v) with
    | inl h => exact ⟨0, fun x => isEmptyElim x⟩
    | inr h => exact ⟨f h.some.val, fun x => cycle_agree N f step v x h.some⟩
  choose g agree using one
  have eq : f = g ∘ owner E := funext fun x => agree _ ⟨x,rfl⟩
  refine ⟨g, fun r => ?_⟩
  have h := hf ((r,false),0)
  rw [original, eq] at h
  exact h

end Hadamard.Alphabet.Cloud

namespace CircuitSAT.Problem

variable {σ : GateSpecification Bool Bool} {m : ℕ} (C : Problem σ m)

/-- The construction works with any numbering, including any order of
occurrences of a shared wire. The default uses finite choice. -/
noncomputable def regular : Regular (Port (Check m)) 2 8 :=
  split (cycle (E := C.initial) (fun _ => Fintype.equivFin _))

theorem regular_iff : Hadamard.Alphabet.Sat C.regular.graph ↔ C.Sat :=
  (cycle_iff _).trans C.initial_iff

theorem regular_size (m : ℕ) :
    Fintype.card (Port (Check m)) = (m+1)*6 ∧
      Fintype.card (Port (Check m) × Fin 2) = (m+1)*12 := by
  simp only [Port, Check, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  constructor <;> ring

theorem regular_far (bad : ¬ C.Sat) : Far C.regular.graph 1 ((m+1)*12) := by
  rw [← (regular_size m).2]
  exact far_of_unsat _ (fun sat => bad (C.regular_iff.mp sat))

end CircuitSAT.Problem
end DeltaCircuit.Interactive.PCP
