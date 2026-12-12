import DeltaCircuitInteractive.PCPExpansionRoutingCost
import DeltaCircuitInteractive.PCPFairCoins

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion.Routing

open Finset

open Walk

variable {n : ℕ}

/-- Store exactly the bits of the vertex number. The size of the domain
is a parameter of the format, not a sentinel or an extra data word. -/
abbrev Image (n : ℕ) := Vector Bool ((n * 8 * 2) * Coins.bits n)

def word (x : Fin n) := (Coins.draw (Equiv.refl (Fin n))).symm (.inl x)

private def flatten {a b : ℕ} (f : Fin a × Fin b → Bool) : Vector Bool (a*b) :=
  Vector.ofFn (f ∘ finProdFinEquiv.symm)

private theorem flatten_get {a b : ℕ} (f : Fin a × Fin b → Bool) (z : Fin a × Fin b) :
    (flatten f)[(finProdFinEquiv z).val] = f z := by
  unfold flatten
  rw [Vector.getElem_ofFn]
  exact congrArg f ((@finProdFinEquiv a b).symm_apply_apply z)

private def bitAt (T : Table n) (p : Fin (n*8*2) × Fin (Coins.bits n)) : Bool :=
  word T.cells[p.1.val] p.2

def encode (T : Table n) : Image n := flatten (bitAt T)

def fetch (data : Image n) (i : Fin 8) (back : Bool) (x : Fin n) :
    Fin n ⊕ Coins.Spare n :=
  let slot := index n ((x,i),back)
  Coins.draw (Equiv.refl (Fin n)) (fun j => data[(finProdFinEquiv (slot,j)).val])

private theorem decode_word (y : Fin n) :
    Coins.draw (Equiv.refl (Fin n)) (word y) = .inl y :=
  Equiv.apply_symm_apply (Coins.draw (Equiv.refl (Fin n))) (Sum.inl y)

theorem encoded_bit (T : Table n) (slot : Fin (n*8*2)) (j : Fin (Coins.bits n)) :
    (encode T)[(finProdFinEquiv (slot,j)).val] = word T.cells[slot.val] j := by
  exact flatten_get (bitAt T) (slot,j)

theorem fetch_encode (T : Table n) (i : Fin 8) (back : Bool) (x : Fin n) :
    fetch (encode T) i back x = .inl (read T.cells i back x) := by
  let slot := index n ((x,i),back)
  have eq : (fun j : Fin (Coins.bits n) => (encode T)[(finProdFinEquiv (slot,j)).val]) =
      word (read T.cells i back x) := funext (encoded_bit T slot)
  unfold fetch
  exact (congrArg (Coins.draw (Equiv.refl (Fin n))) eq).trans (decode_word _)

theorem fetch_family (T : Table n) (i : Fin 8) (back : Bool) (x : Fin n) :
    fetch (encode T) i back x = .inl (entry T.family ((x,i),back)) := by
  rw [fetch_encode]
  cases back <;> rfl

theorem fetch_tables (n : ℕ) (i : Fin 8) (back : Bool) (x : Fin n) :
    fetch (encode (tables n).table) i back x = .inl (entry (recursiveFamily n) ((x,i),back)) := by
  exact (fetch_family (tables n).table i back x).trans
    (congrArg (fun p : Family (Fin n) => (Sum.inl (entry p ((x,i),back)) :
      Fin n ⊕ Coins.Spare n)) (congrFun stored_eq n))

theorem image_size (T : Table n) : (encode T).toArray.size = 16*n*Coins.bits n := by
  rw [Vector.size_toArray]
  ring

/-- Fixed-width address payload across all completed tables. This counts
data bits, not the time needed to calculate a slot or rank a fiber. -/
theorem payload (n : ℕ) :
    7 * (((tables n).written + (tables n).reads) * Coins.bits n) ≤
      (128 + 16*radius) * n * Coins.bits n := by
  obtain ⟨_, w, r⟩ := tables_cost n
  rw [← Nat.mul_assoc, Nat.mul_add 7, Nat.add_mul 128]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add w r)

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion.Routing
