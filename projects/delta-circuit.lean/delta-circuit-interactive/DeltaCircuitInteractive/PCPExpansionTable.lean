import DeltaCircuitInteractive.PCPExpansionRecursion

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion.Routing

open Finset

open Walk

variable {n : ℕ}

abbrev Key (n : ℕ) := (Fin n × Fin 8) × Bool

def index (n : ℕ) : Key n ≃ Fin (n * 8 * 2) :=
  (Equiv.prodCongr finProdFinEquiv finTwoEquiv.symm).trans finProdFinEquiv

abbrev Cells (n : ℕ) := Vector (Fin n) (n * 8 * 2)

def read (v : Cells n) (i : Fin 8) (back : Bool) (x : Fin n) : Fin n :=
  v[(index n ((x,i),back)).val]

def entry (p : Family (Fin n)) (key : Key n) : Fin n :=
  if key.2 then (p key.1.2).symm key.1.1 else p key.1.2 key.1.1

def fill (f : Key n → Fin n) : Cells n := Vector.ofFn (f ∘ (index n).symm)

theorem read_fill (f : Key n → Fin n) (i : Fin 8) (back : Bool) (x : Fin n) :
    read (fill f) i back x = f ((x,i),back) := by
  simp [read, fill]

/-- The two inverse laws refer to stored cells. No evaluator for the
original graph is retained in the data. -/
structure Table (n : ℕ) where
  cells : Cells n
  undo : ∀ i, Function.LeftInverse (read cells i true) (read cells i false)
  redo : ∀ i, Function.RightInverse (read cells i true) (read cells i false)

def Table.family (T : Table n) : Family (Fin n) := fun i =>
  ⟨read T.cells i false, read T.cells i true, T.undo i, T.redo i⟩

def materialize (p : Family (Fin n)) : Table n where
  cells := fill (entry p)
  undo i x := by simp [read_fill, entry]
  redo i x := by simp [read_fill, entry]

theorem materialize_eq (p : Family (Fin n)) : (materialize p).family = p := by
  funext i
  apply Equiv.ext
  intro x
  exact read_fill (entry p) i false x

theorem read_materialize (p : Family (Fin n)) (i : Fin 8) (back : Bool) (x : Fin n) :
    read (materialize p).cells i back x = entry p ((x,i),back) :=
  read_fill _ _ _ _

theorem table_size (T : Table n) : T.cells.toArray.size = 16*n := by
  rw [Vector.size_toArray]
  ring

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion.Routing
