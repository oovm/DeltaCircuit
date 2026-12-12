import DeltaCircuitInteractive.PCPCloudGraph
import Mathlib.Logic.Equiv.Fin.Rotate

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud

open Finset

variable {V R : Type} {d q : ℕ} [Fintype R] {E : Instance V R q}

abbrev Fiber (E : Instance V R q) (v : V) := {x : Port R // owner E x = v}

def assemble (E : Instance V R q) (p : ∀ v, Equiv.Perm (Fiber E v)) : Equiv.Perm (Port R) :=
  let e := Equiv.sigmaFiberEquiv (owner E)
  (e.symm.trans (Equiv.sigmaCongrRight p)).trans e

omit [Fintype R] in
theorem assemble_apply (p : ∀ v, Equiv.Perm (Fiber E v)) (v : V) (x : Fiber E v) :
    assemble E p x.val = (p v x).val := by
  let e := Equiv.sigmaFiberEquiv (owner E)
  change (assemble E p) (e ⟨v, x⟩) = _
  change e ((Equiv.sigmaCongrRight p) (e.symm (e ⟨v, x⟩))) = _
  rw [Equiv.symm_apply_apply]
  rfl

variable [DecidableEq V]

abbrev Numbering (E : Instance V R q) :=
  ∀ v, Fiber E v ≃ Fin (Fintype.card (Fiber E v))

def rotate (N : Numbering E) (v : V) : Equiv.Perm (Fiber E v) :=
  ((N v).trans (finRotate _)).trans (N v).symm

def cycle (N : Numbering E) : Wiring E 1 where
  route _ := assemble E (rotate N)
  same _ x := (rotate N (owner E x) ⟨x,rfl⟩).property

omit [DecidableEq V] [Fintype R] in
private theorem constant {n : ℕ} (h : Fin n → Fin q)
    (step : ∀ i, h i = h (finRotate n i)) (i j : Fin n) : h i = h j := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have all (k : Fin (n+1)) : h 0 = h k := by
      induction k using Fin.induction with
      | zero => rfl
      | succ k ih =>
        have t : finRotate (n+1) k.castSucc = k.succ := finRotate_of_lt k.isLt
        exact ih.trans ((step k.castSucc).trans (congrArg h t))
    exact (all i).symm.trans (all j)

theorem cycle_agree (N : Numbering E) (f : Port R → Fin q)
    (ok : ∀ x, f x = f ((cycle N).route 0 x)) (v : V) (x y : Fiber E v) :
    f x.val = f y.val := by
  let h := fun i => f ((N v).symm i).val
  have step (i) : h i = h (finRotate _ i) := by
    have H := ok ((N v).symm i).val
    rw [cycle, assemble_apply] at H
    simpa only [rotate, Equiv.trans_apply, Equiv.apply_symm_apply] using H
  simpa only [h, Equiv.symm_apply_apply] using constant h step (N v x) (N v y)

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud
