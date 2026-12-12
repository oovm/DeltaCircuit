import DeltaCircuitInteractive.PCPExpansionReduction

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion

open Finset

variable {P : Type} {q d : ℕ}

/-- The extra ports affect the walk, but impose no new constraints. -/
def overlay (G : Regular P d q) (p : Family P) : Regular P (d+8) q where
  step j := Sum.elim G.step p (finSumFinEquiv.symm j)
  test x j := Sum.elim (G.test x) (fun _ _ _ => true) (finSumFinEquiv.symm j)

variable [Fintype P]

theorem overlay_score (G : Regular P d q) (p : Family P) (f : P → Fin q) :
    violated (overlay G p).graph f = violated G.graph f := by
  rw [violated, violated, weight_pair, weight_pair]
  refine sum_congr rfl fun x _ => ?_
  rw [weight, ← Equiv.sum_comp (@finSumFinEquiv d 8), Fintype.sum_sum_type]
  simp only [Regular.graph, Edge.passes, overlay, Equiv.symm_apply_apply, Sum.elim_inl,
    Sum.elim_inr, Bool.not_true, bit, Bool.false_eq_true, ite_false, sum_const_zero,
    add_zero, weight]
  rfl

theorem overlay_iff (G : Regular P d q) (p : Family P) :
    Sat (overlay G p).graph ↔ Sat G.graph := by
  unfold Sat
  apply exists_congr
  intro f
  rw [← violated_zero_iff, overlay_score, violated_zero_iff]

theorem overlay_expands (G : Regular P d q) {p : Family P} (h : CutBound p 16) :
    CutBound (overlay G p).step 16 := by
  intro S small
  refine (h S small).trans (Nat.mul_le_mul_left _ ?_)
  refine sum_le_sum fun x _ => ?_
  rw [← Equiv.sum_comp (@finSumFinEquiv d 8), Fintype.sum_sum_type]
  simp only [overlay, Equiv.symm_apply_apply, Sum.elim_inr]
  exact Nat.le_add_left _ _

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion
