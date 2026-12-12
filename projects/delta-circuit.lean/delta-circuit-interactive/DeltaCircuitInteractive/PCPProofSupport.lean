import DeltaCircuitInteractive.PCPLocality
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace DeltaCircuit.Interactive.PCP

open Finset DeltaCircuit.Probe DeltaCircuit.Budget
open scoped Classical

variable {A B X R : Type} {q : ℕ}

/-- Pulling a table back along an address map preserves the entire run,
even if several old addresses are assigned the same new index. -/
theorem reindex_run (index : A → B) {h : History (A → Bool)}
    (path : Run (Ask (fun i (w : A → Bool) => w i)) (fun _ => []) h q) :
    Run (Ask (fun i (u : B → Bool) => u i)) (fun _ => [])
      (fun u => h (u ∘ index)) q := by
  induction path with
  | initial => exact .initial
  | extend _ step ih =>
    obtain ⟨rfl, ask, update⟩ := step
    exact ih.extend ⟨rfl, index ∘ ask, fun u => update (u ∘ index)⟩

theorem reindex_computes (index : A → B) {f : (A → Bool) → Bool}
    (budget : Computes (fun i (w : A → Bool) => w i) f q) :
    Computes (fun i (u : B → Bool) => u i) (fun u => f (u ∘ index)) q := by
  obtain ⟨h, k, path, ⟨read, ok⟩, cost⟩ := budget
  exact ⟨_, k, reindex_run index path, ⟨read, fun u => ok (u ∘ index)⟩, cost⟩

/-- For each public input one support suffices simultaneously for every
proof and tape. It need not be the same set for different inputs. -/
theorem Verifier.proof_support [Fintype R] (V : Verifier X A R q) (x : X) :
    ∃ S : Finset A, S.card ≤ Fintype.card R * (2^q - 1) ∧
      ∀ w z : A → Bool, (∀ i ∈ S, w i = z i) → ∀ r, V.accept x r w = V.accept x r z := by
  choose scope small stable using V.locality x
  refine ⟨univ.biUnion scope, ?_, ?_⟩
  · calc
      _ ≤ ∑ r, (scope r).card := card_biUnion_le
      _ ≤ ∑ _ : R, (2^q - 1) := sum_le_sum fun r _ => small r
      _ = _ := by simp
  · intro w z eq r
    exact stable r w z fun i hi => eq i (mem_biUnion.mpr ⟨r, mem_univ _, hi⟩)

end DeltaCircuit.Interactive.PCP
