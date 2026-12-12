import DeltaCircuitInteractive.PCPCloudGraph

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud

open Finset

variable {V R : Type} {d q : ℕ} [Fintype R] {E : Instance V R q}

def conflicts (W : Wiring E d) (f : Port R → Fin q) :=
  ∑ x, ∑ i, bit (!(f x == f (W.route i x)))

def changed (E : Instance V R q) (f : Port R → Fin q) (g : V → Fin q) :=
  ∑ x, bit (!(f x == g (owner E x)))

theorem split_score (W : Wiring E d) (f : Port R → Fin q) :
    violated (split W).graph f = 2 * violated (external E) f + conflicts W f := by
  rw [violated, weight_pair]
  simp only [weight, Fin.sum_univ_succ, original, consistency, sum_add_distrib]
  unfold conflicts
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, sum_add_distrib, two_mul, violated, weight]

private theorem repair (e : Edge V q) (a b : Fin q) (g : V → Fin q) :
    bit (!e.passes g) ≤ bit (!e.allow a b) + (bit (!(a == g e.left)) + bit (!(b == g e.right))) := by
  by_cases ha : a = g e.left
  · by_cases hb : b = g e.right
    · simp [Edge.passes, ha, hb]
    · simp [bit, hb]; split <;> omega
  · simp [bit, ha]; split <;> omega

/-- Charge an old constraint to its external check or to one of its
changed endpoints. Each endpoint occurrence is charged at most once. -/
theorem round_bound (E : Instance V R q) (f : Port R → Fin q) (g : V → Fin q) :
    violated E g ≤ violated (external E) f + changed E f g := by
  unfold violated weight changed
  rw [Fintype.sum_prod_type, ← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  rw [Fintype.sum_bool, add_comm (bit (!(f (r,true) == g (owner E (r,true)))))]
  exact repair (E r) (f (r,false)) (f (r,true)) g

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud
