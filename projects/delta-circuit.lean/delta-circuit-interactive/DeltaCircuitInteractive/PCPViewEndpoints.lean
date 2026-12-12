import DeltaCircuitInteractive.PCPViewSlide

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset Cloud

variable {P : Type} {d q t : ℕ}

/-- The extra port is consumed before the old prefix. No displacement
at the far end of the tape affects a prefix of the required length. -/
theorem reporter_roll (G : Regular P d q) (x : P) (a : Fin d) (w : Tape d t)
    (i k : Fin (3*t)) (len : k.val = i.val+1) :
    reporter G x k (roll d (3*t) (a,w)).2 = reporter G (G.step a x) i w := by
  rcases k with ⟨k,hk⟩
  change k = i.val+1 at len
  subst k
  let v := (roll d (3*t) (a,w)).2
  have head : initial (t := t) ⟨i.val+1,hk⟩ v 0 = a :=
    roll_first a w (by omega)
  have tail : (fun r : Fin i.val => initial (t := t) ⟨i.val+1,hk⟩ v r.succ) = initial i w := by
    funext r
    exact roll_next a w (Fin.castLE i.isLt.le r) (by simp; omega)
  change route G (i.val+1) (initial (t := t) ⟨i.val+1,hk⟩ v) x = _
  rw [route, Equiv.trans_apply, head, tail]
  rfl

theorem probe_step (G : Regular P d q) {j : Equiv.Perm (Fin d)} (rev : Reversible G j)
    (p : Check P d t) (s u s' u' : Fin (t+1))
    (hl : s'.val = s.val+1) (hr : u.val = u'.val+1) :
    (probe G s' u' (slide G j t p)).left = (probe G s u p).left ∧
    (probe G s' u' (slide G j t p)).right = (probe G s u p).right := by
  let next := slide G j t p
  have l := reporter_roll G (G.step p.1.2 p.1.1) (j p.1.2) p.2.1.2
    (shifted s p.2.1.1) (shifted s' p.2.1.1) (by simp only [shifted]; omega)
  rw [(rev.2 p.1.2).1, Equiv.symm_apply_apply] at l
  have r := reporter_roll G (G.step p.1.2 p.1.1) next.1.2 next.2.2.2
    (shifted u' p.2.2.1) (shifted u p.2.2.1) (by simp only [shifted]; omega)
  rw [show (roll d (3*t) (next.1.2, next.2.2.2)).2 = p.2.2.2 from slide_right G j p] at r
  exact ⟨l, r.symm⟩

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
