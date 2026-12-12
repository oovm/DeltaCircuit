import DeltaCircuitInteractive.PCPIncidence
import Mathlib.Data.List.OfFn

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet

open BLR Finset

def View.ofList {A : Type} (xs : List A) (read : List Bool → Bool) : View A xs.length :=
  ⟨xs.get, fun b => read (List.ofFn b)⟩

theorem View.ofList_apply {A : Type} (xs : List A) (read : List Bool → Bool) (p : A → Bool) :
    (ofList xs read).check (fun i => p ((ofList xs read).addr i)) =
      read ((Schedule.fixed xs).answers p) := by
  rw [Schedule.fixed_answers]
  exact congrArg read (List.ofFn_getElem_eq_map xs p)

variable {V R : Type} {q : ℕ} (E : Instance V R q)

def views (s : Tapes R q) : View (Address V R q) 9 :=
  View.ofList (Composition.queries (blocks E) s) ((reduce V R q).read E s)

theorem views_accept (p : Address V R q → Bool) (s : Tapes R q) :
    View.accepts (views E) p s = (reduce V R q).verifier.accept E s p :=
  View.ofList_apply (Composition.queries (blocks E) s) ((reduce V R q).read E s) p

theorem views_rejected [Fintype R] (p : Address V R q → Bool) :
    weight (fun s => !View.accepts (views E) p s) = (reduce V R q).verifier.rejected E p := by
  rw [weight, Verifier.rejected]
  refine sum_congr rfl fun s _ => ?_
  rw [views_accept]
  cases (reduce V R q).verifier.accept E s p <;> rfl

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet
