import DeltaCircuitInteractive.PCPViewPower

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset Cloud

variable {P : Type} {d q t : ℕ}

def takeTape {L k : ℕ} (h : k ≤ L) (w : Fin L → Fin d) : Fin k → Fin d :=
  fun i => w (Fin.castLE h i)

def front {k : ℕ} (a : Fin d) (w : Fin k → Fin d) : Fin (k+1) → Fin d :=
  Fin.cons a w

theorem take_roll {L k : ℕ} (h : k+1 ≤ L) (a : Fin d) (w : Fin L → Fin d) :
    takeTape h (roll d L (a,w)).2 =
      front a (takeTape (Nat.le_of_succ_le h) w) := by
  funext i
  cases i using Fin.cases with
  | zero => rw [front, Fin.cons_zero]; exact roll_first a w (by omega)
  | succ i =>
    rw [front, Fin.cons_succ]
    exact roll_next a w (Fin.castLE (Nat.le_of_succ_le h) i) (by simp; omega)

variable (G : Regular P d q) (j : Equiv.Perm (Fin d)) (M : P × Fin d → Bool)

/-- Number of marked edges seen as the distinguished position moves. -/
def traceCount (p : Check P d t) (k : ℕ) :=
  ∑ i : Fin k, bit (M ((slide G j t ^ i.val) p).1)

theorem trace_step (p : Check P d t) (k : ℕ) :
    traceCount G j M p (k+1) = bit (M p.1) + traceCount G j M (slide G j t p) k := by
  unfold traceCount
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Equiv.Perm.one_apply, Fin.val_succ, pow_succ,
    Equiv.Perm.mul_apply]

theorem trace_visits (p : Check P d t) {k : ℕ} (hk : k ≤ 3*t) :
    traceCount G j M p (k+1) =
      visits G M (k+1) p.1.1 (front p.1.2 (takeTape hk p.2.2.2)) := by
  induction k generalizing p with
  | zero => simp [traceCount, visits, front]
  | succ k ih =>
    have tail := take_roll hk (slide G j t p).1.2 (slide G j t p).2.2.2
    rw [slide_right] at tail
    rw [trace_step, ih (slide G j t p) (Nat.le_of_succ_le hk), visits]
    rw [← tail]
    rfl

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
