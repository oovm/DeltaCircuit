import DeltaCircuitInteractive.PCPExpansionRoutingLayer

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion.Routing

open Finset

open Walk

variable {n m r t : ℕ}

/-- Counts completed address cells and child-table reads. No cost is
assigned here to creating seeds, ranking a group, or arithmetic. -/
structure Result (n : ℕ) extends Batch n where
  written : ℕ

def initial (p : Family (Fin n)) : Result n :=
  let T := materialize p
  ⟨⟨T, 0⟩, T.cells.toArray.size⟩

def extend (e : Fin n ≃ Fin (m * 32^t + r)) (extra : Fin r ↪ Fin m)
    (seeds : Seeds (32^t)) (child : Result m) : Result n :=
  let a := layer e extra seeds child.table
  ⟨⟨a.table, child.reads + a.reads⟩, child.written + a.table.cells.toArray.size⟩

def splitIndex (n D : ℕ) : Fin n ≃ Fin (n / D * D + n % D) :=
  finCongr (by rw [Nat.mul_comm, Nat.div_add_mod])

def build (many : 8 ≤ 32^t) (base : Bases (32^t)) (seeds : Seeds (32^t))
    (n : ℕ) : Result n :=
  if h : 32^t * 32^t ≤ n then
    let child := build many base seeds (n / 32^t)
    extend (splitIndex n (32^t)) (spare many h) seeds child
  else initial (base n (Nat.lt_of_not_ge h))
termination_by n
decreasing_by exact quotient_lt many h

theorem build_eq (many : 8 ≤ 32^t) (base : Bases (32^t)) (seeds : Seeds (32^t)) (n : ℕ) :
    (build many base seeds n).table.family = grow many base seeds n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [build, grow]
    split
    next h =>
      let T := (build many base seeds (n / 32^t)).table
      have eq := (layer_spec (splitIndex n (32^t)) (spare many h) seeds T).1
      have smaller : T.family = grow many base seeds (n / 32^t) := ih _ (quotient_lt many h)
      rw [smaller] at eq
      exact eq
    next h => exact materialize_eq _

def tables (n : ℕ) : Result n :=
  build radius_many (fun m _ => reference m) (fun m _ => Seed.select m) n

def stored : Generator := fun n => (tables n).table.family

theorem stored_eq : stored = recursiveFamily :=
  funext (build_eq radius_many (fun m _ => reference m) (fun m _ => Seed.select m))

theorem stored_valid : Valid stored := by
  rw [stored_eq]
  exact recursive_valid

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion.Routing
