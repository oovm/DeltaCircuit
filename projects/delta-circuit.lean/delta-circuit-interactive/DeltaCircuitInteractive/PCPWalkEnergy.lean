import DeltaCircuitInteractive.PCPWalkLayers

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk

open Finset Cloud

variable {P : Type} {d e q : ℕ}

variable [Fintype P]

def energy (G : Regular P d q) (f : P → ℕ) :=
  ∑ x, ∑ i, (f x - f (G.step i x))^2

/-- Positive drops suffice because the layer sets count outgoing edges. -/
private theorem edge_bound (a b L : ℕ) :
    2*L*(a^2-b^2) ≤ L^2*(a-b)^2 + (2*a^2 + 2*b^2) := by
  by_cases h : b ≤ a
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, show (b+z)^2-b^2 = 2*b*z + z^2 by
      rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring]
    have sq : 2 * (L*z) * (2*b+z) ≤ (L*z)^2 + (2*b+z)^2 := by
      rcases le_total (L*z) (2*b+z) with h | h
      · obtain ⟨t, eq⟩ := Nat.exists_eq_add_of_le h
        rw [eq]; nlinarith
      · obtain ⟨t, eq⟩ := Nat.exists_eq_add_of_le h
        rw [eq]; nlinarith
    nlinarith only [sq, Nat.zero_le (z^2)]
  · rw [Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left (le_of_not_ge h) _), Nat.mul_zero]
    exact Nat.zero_le _

theorem transport (G : Regular P d q) (f : P → ℕ) :
    ∑ x, ∑ i, f (G.step i x) = d * ∑ x, f x := by
  rw [sum_comm]
  refine (sum_const_nat (m := ∑ x, f x) (fun i _ => Equiv.sum_comp (G.step i) f)).trans ?_
  rw [card_univ, Fintype.card_fin]

theorem energy_bound (G : Regular P d q) (f : P → ℕ) (L : ℕ) :
    2*L*(∑ x, ∑ i, (f x ^ 2 - f (G.step i x) ^ 2)) ≤
      L^2 * energy G f + 4*d*(∑ x, f x ^ 2) := by
  have h := sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun i _ => edge_bound (f x) (f (G.step i x)) L
  simp only [sum_add_distrib, ← mul_sum] at h
  have move := transport G (fun x => f x ^ 2)
  have stay : ∑ x, ∑ _ : Fin d, f x ^ 2 = d * ∑ x, f x ^ 2 := by
    simp [← mul_sum]
  rw [move, stay] at h
  unfold energy
  exact h.trans_eq (by ring)

theorem sparse_energy (G : Regular P d q) (hd : 0 < d) {c : ℕ} (exp : CutBound G.step c)
    (f : P → ℕ) (sparse : Sparse f) :
    ∑ x, f x ^ 2 ≤ 4*d*c^2 * energy G f := by
  have hs : Sparse (fun x => f x ^ 2) := by
    have eq : level (fun x => f x ^ 2) 0 = level f 0 := by
      funext x
      cases h : f x with
      | zero => simp [level, h]
      | succ n => simp [level, h]
    rw [Sparse, eq]
    exact sparse
  have co := coarea G exp _ hs
  have pre := Nat.mul_le_mul_left (2*(4*d)) co
  rw [← Nat.mul_assoc (2*(4*d)) c, Nat.mul_assoc 2 (4*d) c] at pre
  have h := pre.trans (energy_bound G f (4*d*c))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 4) hd)
  nlinarith only [h]

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk
