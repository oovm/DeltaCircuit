import DeltaCircuit.AdaptiveProbe
import DeltaCircuitInteractive.BLRDistance

namespace DeltaCircuit.Interactive.BLR

open DeltaCircuit.Budget DeltaCircuit.Probe

variable {n : Nat}

/-- The hidden object is the entire truth table. Each query reads one bit. -/
def lookup (x : Cube n) (f : Cube n → Bool) : Bool := f x

/-- A seed fixes the addresses before any table entry is observed.
The history keeps the latest answer at the head. -/
theorem trial_run (x t : Cube n) :
    Run (Ask lookup) (fun _ => [])
      (fun f => [f t, f (shift x t), f x]) 3 := by
  have first : Run (Ask lookup) (fun _ => []) (fun f => [f x]) 1 :=
    (Run.initial (edge := Ask (lookup (n := n))) (start := fun _ => [])).extend
      (k := 1) ⟨rfl, fun _ => x, fun _ => rfl⟩
  have second : Run (Ask lookup) (fun _ => []) (fun f => [f (shift x t), f x]) 2 :=
    first.extend ⟨rfl, fun _ => shift x t, fun _ => rfl⟩
  exact second.extend ⟨rfl, fun _ => t, fun _ => rfl⟩

def decodeTrial : List Bool → Bool
  | [ft, fxt, fx] => (fx != fxt) == ft
  | _ => false

theorem trial_computes (x t : Cube n) :
    Computes lookup (fun f => accepts f x t) 3 :=
  ⟨_, 3, trial_run x t, ⟨decodeTrial, fun _ => rfl⟩, le_rfl⟩

/-- A single tester, with seeds independent of the table, has perfect
completeness and rejects at least the relative distance to linearity. -/
theorem three_query_test (n : Nat) :
    ∃ test : Cube n → Cube n → (Cube n → Bool) → Bool,
      (∀ x t, Computes lookup (test x t) 3) ∧
      (∀ f, Linear f → ∀ x t, test x t f = true) ∧
      (∀ f d, (∀ g, Linear g → d ≤ distance f g) →
        Fintype.card (Cube n) * d ≤
          ∑ x, ∑ t, (if test x t f then 0 else 1 : ℕ)) := by
  refine ⟨fun x t f => accepts f x t, trial_computes, ?_, ?_⟩
  · exact fun f hf x t => (accepts_iff f x t).mpr (hf x t)
  · intro f d far
    obtain ⟨g, hg, bound⟩ := soundness f
    exact (Nat.mul_le_mul_left _ (far g hg)).trans bound

end DeltaCircuit.Interactive.BLR
