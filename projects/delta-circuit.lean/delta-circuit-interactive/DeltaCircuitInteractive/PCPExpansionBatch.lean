import DeltaCircuitInteractive.PCPExpansionRow

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion.Routing

open Finset

open Walk

variable {n : ℕ}

/-- A completed table and the number of child lookups performed to build it. -/
structure Batch (n : ℕ) where
  table : Table n
  reads : ℕ

def evaluate (f : Key n → Fin n × ℕ) : Vector (Fin n × ℕ) (n * 8 * 2) :=
  Vector.ofFn (f ∘ (index n).symm)

theorem addresses (f : Key n → Fin n × ℕ) {p : Family (Fin n)}
    (ok : ∀ k, (f k).1 = entry p k) :
    (evaluate f).map Prod.fst = (materialize p).cells := by
  apply Vector.ext
  intro i hi
  simp [evaluate, materialize, fill, ok]

/-- Evaluate each key once. Both the addresses and the accounting
pass consume the same vector, not a second execution of the routes. -/
def batch (f : Key n → Fin n × ℕ) (p : Family (Fin n))
    (ok : ∀ k, (f k).1 = entry p k) : Batch n :=
  let rows := evaluate f
  { table := {
      cells := rows.map Prod.fst
      undo := by
        dsimp only [rows]
        rw [addresses f ok]
        exact (materialize p).undo
      redo := by
        dsimp only [rows]
        rw [addresses f ok]
        exact (materialize p).redo }
    reads := ∑ j : Fin (n * 8 * 2), (rows[j.val]).2 }

theorem batch_spec (f : Key n → Fin n × ℕ) (p : Family (Fin n))
    (ok : ∀ k, (f k).1 = entry p k) :
    (batch f p ok).table.family = p ∧ (batch f p ok).reads = ∑ k, (f k).2 := by
  constructor
  · funext i
    apply Equiv.ext
    intro x
    change read ((evaluate f).map Prod.fst) i false x = _
    rw [addresses f ok]
    exact read_materialize p i false x
  · change (∑ j : Fin (n * 8 * 2), ((evaluate f)[j.val]).2) = _
    simpa only [evaluate, Vector.getElem_ofFn, Fin.eta, Function.comp_apply] using
      (Equiv.sum_comp (index n).symm (fun k => (f k).2))

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion.Routing
