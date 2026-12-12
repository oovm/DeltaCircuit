import DeltaCircuitInteractive.PCPExpansionNormalize

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk

open Finset Cloud

variable {P : Type} {d e q : ℕ}

def join (G : Regular P d q) (H : Regular P e q) : Regular P (d+e) q where
  step i := Sum.elim G.step H.step (finSumFinEquiv.symm i)
  test x i := Sum.elim (G.test x) (H.test x) (finSumFinEquiv.symm i)

/-- The origin and the argument order both change on a reverse step. -/
def reverse (G : Regular P d q) : Regular P d q where
  step i := (G.step i).symm
  test x i a b := G.test ((G.step i).symm x) i b a

def idle (P : Type) (d q : ℕ) : Regular P d q where
  step _ := Equiv.refl _
  test _ _ _ _ := true

def lazyWalk (G : Regular P d q) : Regular P ((d+d)+(d+d)) q :=
  join (join G (reverse G)) (idle P (d+d) q)

variable [Fintype P]

theorem join_score (G : Regular P d q) (H : Regular P e q) (f : P → Fin q) :
    violated (join G H).graph f = violated G.graph f + violated H.graph f := by
  simp only [violated, weight, Fintype.sum_prod_type]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (@finSumFinEquiv d e), Fintype.sum_sum_type]
  simp only [Regular.graph, Edge.passes, join, Equiv.symm_apply_apply, Sum.elim_inl,
    Sum.elim_inr]

theorem reverse_score (G : Regular P d q) (f : P → Fin q) :
    violated (reverse G).graph f = violated G.graph f := by
  simp only [violated, weight, Fintype.sum_prod_type]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (G.step i)]
  simp only [Regular.graph, Edge.passes, reverse, Equiv.symm_apply_apply]

theorem lazy_score (G : Regular P d q) (f : P → Fin q) :
    violated (lazyWalk G).graph f = 2 * violated G.graph f := by
  have zero : violated (idle P (d+d) q).graph f = 0 :=
    (violated_zero_iff _ _).mpr fun _ => rfl
  rw [lazyWalk, join_score, join_score, reverse_score, zero, add_zero, two_mul]

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk
