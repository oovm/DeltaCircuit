import DeltaCircuitInteractive.PCPWalkHitGap

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset Cloud

variable {P : Type} {d q t : ℕ}

/-- A table at the endpoint, indexed by the incoming port string.
The alphabet depends on the radius and the two local cardinalities only. -/
abbrev Report (d q t : ℕ) := (i : Fin (3*t)) → (Fin i.val → Fin d) → Fin q

abbrev Tape (d t : ℕ) := Fin (3*t) → Fin d

def route (G : Regular P d q) : (l : ℕ) → (Fin l → Fin d) → Equiv.Perm P
  | 0, _ => Equiv.refl P
  | l+1, w => (G.step (w 0)).trans (route G l (fun i => w i.succ))

theorem route_eq (G : Regular P d q) (l : ℕ) (w : Fin l → Fin d) (x : P) :
    route G l w x = endpoint G l w x := by
  induction l generalizing x with
  | zero => rfl
  | succ l ih => exact ih (fun i => w i.succ) (G.step (w 0) x)

def initial (i : Fin (3*t)) (w : Tape d t) : Fin i.val → Fin d :=
  fun j => w (Fin.castLE i.isLt.le j)

def reporter (G : Regular P d q) (x : P) (i : Fin (3*t)) (w : Tape d t) : P :=
  route G i.val (initial i w) x

def opinion (G : Regular P d q) (r : P → Report d q t)
    (x : P) (i : Fin (3*t)) (w : Tape d t) : Fin q :=
  r (reporter G x i w) i (initial i w)

def honest (G : Regular P d q) (a : P → Fin q) (x : P) : Report d q t :=
  fun i w => a ((route G i.val w).symm x)

theorem honest_opinion (G : Regular P d q) (a : P → Fin q)
    (x : P) (i : Fin (3*t)) (w : Tape d t) :
    opinion G (honest G a) x i w = a x := by
  simp [opinion, honest, reporter]

theorem report_size (d q t : ℕ) :
    Fintype.card (Report d q t) = ∏ i : Fin (3*t), q^(d^i.val) := by
  unfold Report
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_fin]

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
