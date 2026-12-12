import DeltaCircuitInteractive.PCPWalkReverse

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk

open Finset Cloud

variable {P : Type} {d e q : ℕ}

variable [Fintype P]

def exits (G : Regular P d q) (S : P → Bool) :=
  ∑ x, ∑ i, bit (S x && !S (G.step i x))

theorem join_exits (G : Regular P d q) (H : Regular P e q) (S : P → Bool) :
    exits (join G H) S = exits G S + exits H S := by
  unfold exits
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (@finSumFinEquiv d e), Fintype.sum_sum_type]
  simp only [join, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

/-- Balance is per permutation; no regularity of the set is required. -/
theorem balance (p : Equiv.Perm P) (S : P → Bool) :
    ∑ x, bit (S x && !S (p.symm x)) = ∑ x, bit (S x && !S (p x)) := by
  have eq : ∑ x, bit (S (p x)) = ∑ x, bit (S x) := Equiv.sum_comp p (fun x => bit (S x))
  rw [← Equiv.sum_comp p (fun x => bit (S x && !S (p.symm x)))]
  suffices z : (∑ x, bit (S (p x) && !S (p.symm (p x)))) + (∑ x, bit (S x)) =
      (∑ x, bit (S x && !S (p x))) + (∑ x, bit (S x)) from Nat.add_right_cancel z
  conv_rhs => rhs; rw [← eq]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [Equiv.symm_apply_apply]
  cases S x <;> cases S (p x) <;> rfl

theorem lazy_exits (G : Regular P d q) (S : P → Bool) :
    exits (lazyWalk G) S = 2 * exits G S := by
  have rev : exits (reverse G) S = exits G S := by
    unfold exits
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun i _ => balance (G.step i) S
  have zero : exits (idle P (d+d) q) S = 0 := by
    refine sum_eq_zero fun x _ => sum_eq_zero fun i _ => ?_
    change bit (S x && !S x) = 0
    cases S x <;> rfl
  rw [lazyWalk, join_exits, join_exits, rev, zero, add_zero, two_mul]

theorem lazy_expands (G : Regular P d q) {c : ℕ} (h : CutBound G.step (2*c)) :
    CutBound (lazyWalk G).step c := by
  intro S small
  change weight S ≤ c * exits (lazyWalk G) S
  rw [lazy_exits, ← Nat.mul_assoc, Nat.mul_comm c]
  exact h S small

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk
