import DeltaCircuit.ExactResponse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-! BLR tests a function on a uniform base point and a uniform perturbation.
No syntactic promise on its implementation is needed. -/

namespace DeltaCircuit.Interactive.BLR

open Finset

abbrev Cube (n : Nat) := Fin n → Bool

variable {n : Nat}

def shift (x t : Cube n) : Cube n := fun i => x i != t i

def delta (f : Cube n → Bool) (x t : Cube n) : Bool := f x != f (shift x t)

theorem delta_exact (f : Cube n → Bool) :
    ExactResponse shift (fun b d => b != d) f (delta f) := by
  intro x t
  unfold delta
  cases f x <;> cases f (shift x t) <;> rfl

/-- On F₂, additivity is linearity, including the value at zero. -/
def Linear (f : Cube n → Bool) : Prop :=
  ∀ x t, f (shift x t) = (f x != f t)

theorem Linear.zero {f : Cube n → Bool} (h : Linear f) :
    f (fun _ => false) = false := by
  have eq := h (fun _ => false) (fun _ => false)
  change f (fun _ => false) = (f (fun _ => false) != f (fun _ => false)) at eq
  simpa using eq

def accepts (f : Cube n → Bool) (x t : Cube n) : Bool := delta f x t == f t

theorem accepts_iff (f : Cube n → Bool) (x t : Cube n) :
    accepts f x t = true ↔ f (shift x t) = (f x != f t) := by
  unfold accepts delta
  cases f x <;> cases f t <;> cases f (shift x t) <;> decide

theorem perfect_iff_exact (f : Cube n → Bool) :
    (∀ x t, accepts f x t = true) ↔
      ExactResponse shift (fun b d => b != d) f (fun _ t => f t) := by
  constructor
  · exact fun h x t => ((accepts_iff f x t).mp (h x t)).symm
  · exact fun h x t => (accepts_iff f x t).mpr (h x t).symm

def rejects (f : Cube n → Bool) : ℕ :=
  ∑ x, ∑ t, if accepts f x t then 0 else 1

def distance (f g : Cube n → Bool) : ℕ :=
  ∑ x, if f x = g x then 0 else 1

theorem rejects_zero_iff (f : Cube n → Bool) : rejects f = 0 ↔ Linear f := by
  simp [rejects, accepts_iff, Linear]

/-- A constant affine offset is visible to BLR even though it disappears
from the derivative. -/
theorem constant_one_rejects (n : Nat) :
    rejects (fun _ : Cube n => true) = Fintype.card (Cube n) ^ 2 := by
  simp [rejects, accepts, delta, sq]

end DeltaCircuit.Interactive.BLR
