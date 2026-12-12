import DeltaCircuitInteractive.PCPLabelDistance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet

open BLR Finset

variable {V : Type} {q : ℕ}

def portIndex (q : ℕ) : (Bool × Cube q) ≃ Fin (2 * 2^q) :=
  let mask : Cube q ≃ Fin (2^q) :=
    (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv
  (Equiv.prodCongr finTwoEquiv.symm mask).trans finProdFinEquiv

def labels (q : ℕ) : Fin (q*q) ≃ (Fin q × Fin q) := finProdFinEquiv.symm

structure Edge (V : Type) (q : ℕ) where
  left : V
  right : V
  allow : Fin q → Fin q → Bool

namespace Edge

variable (e : Edge V q)

def legal (j : Fin (q*q)) := e.allow ((labels q) j).1 ((labels q) j).2

def passes (label : V → Fin q) := e.allow (label e.left) (label e.right)

def block : Block (V × Cube q) (q*q) (q*q) 2 (2 * 2^q) where
  sys := selector e.legal
  form p j :=
    let z := (portIndex q).symm p
    z.2 (if z.1 then ((labels q) j).2 else ((labels q) j).1)
  addr p :=
    let z := (portIndex q).symm p
    (if z.1 then e.right else e.left, z.2)

theorem port_errors (w : V × Cube q → Bool) (j : Fin (q*q)) :
    e.block.mistakes w (fun v => v j) =
      errors (fun r => w (e.left,r)) ((labels q) j).1 +
      errors (fun r => w (e.right,r)) ((labels q) j).2 := by
  unfold Block.mistakes weight
  rw [← Equiv.sum_comp (portIndex q), Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [block, Equiv.symm_apply_apply, Bool.false_eq_true, ite_false, ite_true]
  exact Nat.add_comm _ _

theorem realize (label : V → Fin q) (ok : e.passes label = true) :
    ∃ g, e.block.Realizes (fun p => p.2 (label p.1)) g := by
  let j := (labels q).symm (label e.left, label e.right)
  have hit : e.legal j = true := by simpa only [legal, j, Equiv.apply_symm_apply, passes] using ok
  refine ⟨fun v => v j, fun _ _ => rfl, selector_valid _ j hit, ?_⟩
  intro p
  obtain ⟨⟨side, r⟩, rfl⟩ := (portIndex q).surjective p
  cases side <;> simp [block, j]

end Edge

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet
