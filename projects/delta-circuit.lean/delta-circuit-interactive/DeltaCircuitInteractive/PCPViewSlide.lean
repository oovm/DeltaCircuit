import DeltaCircuitInteractive.PCPViewProbe

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset Cloud

variable {P : Type} {d q t : ℕ}

/-- Insert a port at the front and retain the displaced last port.
Both operations make sense even for a tape of length zero. -/
def roll (d L : ℕ) : Equiv.Perm (Fin d × (Fin L → Fin d)) :=
  (Fin.consEquiv (fun _ : Fin (L+1) => Fin d)).trans
    (Fin.snocEquiv (fun _ : Fin (L+1) => Fin d)).symm

theorem roll_first {L : ℕ} (a : Fin d) (w : Fin L → Fin d) (h : 0 < L) :
    (roll d L (a,w)).2 ⟨0,h⟩ = a := by
  change Fin.cons (α := fun _ : Fin (L+1) => Fin d) a w 0 = a
  rw [Fin.cons_zero]

theorem roll_next {L : ℕ} (a : Fin d) (w : Fin L → Fin d) (i : Fin L)
    (h : i.val+1 < L) : (roll d L (a,w)).2 ⟨i.val+1,h⟩ = w i := by
  change Fin.cons (α := fun _ : Fin (L+1) => Fin d) a w i.succ = w i
  rw [Fin.cons_succ]

/-- Move the distinguished edge one step to the right. Its reverse enters
the left tape. The displaced port fills the back of the right tape. -/
def slide (G : Regular P d q) (j : Equiv.Perm (Fin d)) (t : ℕ) :
    Equiv.Perm (Check P d t) where
  toFun p :=
    let L := roll d (3*t) (j p.1.2, p.2.1.2)
    let R := (roll d (3*t)).symm (L.1, p.2.2.2)
    ((G.step p.1.2 p.1.1, R.1), (p.2.1.1, L.2), (p.2.2.1, R.2))
  invFun p :=
    let R := roll d (3*t) (p.1.2, p.2.2.2)
    let L := (roll d (3*t)).symm (R.1, p.2.1.2)
    let i := j.symm L.1
    (((G.step i).symm p.1.1, i), (p.2.1.1, L.2), (p.2.2.1, R.2))
  left_inv := by
    rintro ⟨⟨x,i⟩,⟨l,w⟩,⟨r,v⟩⟩
    simp only [Prod.mk.eta, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨⟨x,i⟩,⟨l,w⟩,⟨r,v⟩⟩
    simp only [Prod.mk.eta, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

theorem slide_left (G : Regular P d q) (j : Equiv.Perm (Fin d)) (p : Check P d t) :
    (slide G j t p).2.1.2 = (roll d (3*t) (j p.1.2, p.2.1.2)).2 := rfl

theorem slide_right (G : Regular P d q) (j : Equiv.Perm (Fin d)) (p : Check P d t) :
    (roll d (3*t) ((slide G j t p).1.2, (slide G j t p).2.2.2)).2 = p.2.2.2 := by
  simp only [slide, Equiv.coe_fn_mk, Prod.mk.eta, Equiv.apply_symm_apply]

theorem slide_sum [Fintype P] (G : Regular P d q) (j : Equiv.Perm (Fin d))
    (k : ℕ) (f : Check P d t → ℕ) :
    ∑ p, f ((slide G j t ^ k) p) = ∑ p, f p :=
  Equiv.sum_comp (slide G j t ^ k) f

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
