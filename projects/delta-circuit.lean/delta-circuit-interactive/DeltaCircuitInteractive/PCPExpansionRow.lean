import DeltaCircuitInteractive.PCPExpansionTrace

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion.Routing

open Finset

open Walk

variable {m r t : ℕ}

def jump (T : Table m) (back : Bool) :
    Padded (Fin m) (Fin r) 32 t → Padded (Fin m) (Fin r) 32 t × ℕ
  | .inl (x,w) =>
    let z := follow T back t w x
    (.inl (z.1,w), z.2)
  | .inr y => (.inr y, 0)

theorem jump_spec (T : Table m) (back : Bool) (z : Padded (Fin m) (Fin r) 32 t) :
    (jump T back z).1 =
      directed (crossing (lazyWalk (walkBase T.family)) (Fin r) t) back z ∧
    (jump T back z).2 ≤ t := by
  rcases z with ⟨x,w⟩ | y
  · have f := follow_spec T back w x
    refine ⟨?_, f.2⟩
    exact (congrArg (fun y => (Sum.inl (y,w) : Padded (Fin m) (Fin r) 32 t)) f.1).trans
      (by cases back <;> rfl)
  · cases back <;> exact ⟨rfl, Nat.zero_le _⟩

/-- Only port zero calls the smaller table. The local permutations
are built from the group order and the bounded seeds alone. -/
def row (extra : Fin r ↪ Fin m) (seeds : Seeds (32^t)) (T : Table m)
    (i : Fin 8) (back : Bool) (x : Fin (m * 32^t + r)) : Fin (m * 32^t + r) × ℕ :=
  let e := paddedIndex m r 32 t
  let z := e.symm x
  Fin.cases (motive := fun _ => Unit → Fin (m * 32^t + r) × ℕ)
    (fun _ => let p := jump T back z; (e p.1, p.2))
    (fun j _ => (e (directed (internal (parent extra) (localPorts extra seeds) j) back z), 0)) i ()

theorem row_spec (extra : Fin r ↪ Fin m) (seeds : Seeds (32^t)) (T : Table m)
    (i : Fin 8) (back : Bool) (x : Fin (m * 32^t + r)) :
    (row extra seeds T i back x).1 = directed (liftFamily extra T.family seeds i) back x ∧
    (row extra seeds T i back x).2 ≤ if i = 0 then t else 0 := by
  let e := paddedIndex m r 32 t
  cases i using Fin.cases with
  | zero =>
    have h := jump_spec T back (e.symm x)
    refine ⟨?_, h.2⟩
    exact (congrArg e h.1).trans (by cases back <;> rfl)
  | succ j =>
    rw [ite_eq_right (Fin.succ_ne_zero j)]
    cases back <;> exact ⟨rfl, le_rfl⟩

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion.Routing
