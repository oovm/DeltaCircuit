import DeltaCircuitInteractive.PCPQuadraticVerifier
import Mathlib.Logic.Equiv.Fin.Basic

namespace DeltaCircuit.Interactive.PCP.Hadamard

open BLR

variable {n : ℕ}

def dim (n : ℕ) := n + n*n

def indices (n : ℕ) : (Fin n ⊕ (Fin n × Fin n)) ≃ Fin (dim n) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

def single (i : Fin n) : Cube (dim n) := unitMask (indices n (.inl i))

def pair (i j : Fin n) : Cube (dim n) := unitMask (indices n (.inr (i,j)))

def liftBits (w : Cube n) : Cube (dim n) :=
  fun k => Sum.elim w (fun p => w p.1 && w p.2) ((indices n).symm k)

theorem lift_single (w : Cube n) (i : Fin n) : parity (liftBits w) (single i) = w i := by
  rw [single, parity_unit]
  simp [liftBits]

theorem lift_pair (w : Cube n) (i j : Fin n) :
    parity (liftBits w) (pair i j) = (w i && w j) := by
  rw [pair, parity_unit]
  simp [liftBits]

structure Cell (n : ℕ) where
  out : Fin n
  a : Fin n
  b : Fin n
  op : Bool → Bool → Bool

namespace Cell

variable (C : Cell n)

def Holds (w : Cube n) : Prop := w C.out = C.op (w C.a) (w C.b)

def scale (c : Bool) (v : Cube (dim n)) : Cube (dim n) := if c then v else fun _ => false

theorem linear_scale {g : Cube (dim n) → Bool} (hg : Linear g)
    (c : Bool) (v : Cube (dim n)) : g (scale c v) = (c && g v) := by
  cases c
  · exact hg.zero
  · rfl

def rhs := C.op false false

/-- The multilinear polynomial of a binary truth table over F₂. -/
def row : Cube (dim n) :=
  shift (single C.out) (shift (scale (C.op true false != C.rhs) (single C.a))
    (shift (scale (C.op false true != C.rhs) (single C.b))
      (scale ((C.op true true != C.op true false) != (C.op false true != C.rhs))
        (pair C.a C.b))))

private theorem truth_table (f : Bool → Bool → Bool) (x y z : Bool) :
    (z != (((f true false != f false false) && x) !=
      (((f false true != f false false) && y) !=
        (((f true true != f true false) != (f false true != f false false)) && (x && y))))) =
      f false false ↔ z = f x y := by
  cases x <;> cases y <;> cases z <;>
    cases f true true <;> cases f true false <;> cases f false true <;> cases f false false <;> decide

theorem row_iff {g : Cube (dim n) → Bool} (hg : Linear g)
    (prod : ∀ i j, g (pair i j) = (g (single i) && g (single j))) :
    g C.row = C.rhs ↔ C.Holds (fun i => g (single i)) := by
  simp only [row, hg _ _, linear_scale hg, prod]
  exact truth_table C.op _ _ _

end Cell

end DeltaCircuit.Interactive.PCP.Hadamard
