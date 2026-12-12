import DeltaCircuitInteractive.PCPExpansionLayer

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion

open Finset

private theorem geometric (B : ℕ → ℕ) (M n : ℕ) (h : ∀ i < n, 4^(i+1) * B i ≤ M) :
    4^n * (3 * ∑ i ∈ range n, B i) + M ≤ 4^n * M := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    have last := h n (by omega)
    rw [sum_range_succ, pow_succ]
    rw [pow_succ] at last
    nlinarith only [prev, last]

def bad (P : Type) [Fintype P] [DecidableEq P] : Finset (Family P) :=
  (range (Fintype.card P / 2)).biUnion fun i => layer P (i+1)

theorem bad_bound (P : Type) [Fintype P] [DecidableEq P] :
    3 * (bad P).card ≤ Fintype.card (Family P) := by
  have h := geometric (fun i => (layer P (i+1)).card) (Fintype.card (Family P))
    (Fintype.card P / 2) (fun i hi => layer_bound P (i+1) (by omega))
  refine (Nat.mul_le_mul_left 3 (card_biUnion_le (s := range (Fintype.card P / 2))
    (t := fun i => layer P (i+1)))).trans ?_
  exact Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_right _ _) h) (by positivity)

/-- Outside the union, the same eight permutations work simultaneously
for every nonempty set up to half the vertex count. -/
theorem avoiding (P : Type) [Fintype P] [DecidableEq P] :
    ∃ p : Family P, ∀ k, 0 < k → 2*k ≤ Fintype.card P → p ∉ layer P k := by
  have size := bad_bound P
  have pos : 0 < Fintype.card (Family P) := Fintype.card_pos
  obtain ⟨p,_,hp⟩ := exists_mem_notMem_of_card_lt_card
    (show (bad P).card < (univ : Finset (Family P)).card by rw [card_univ]; omega)
  refine ⟨p, ?_⟩
  rintro (_ | k) hk small h
  · omega
  · exact hp (mem_biUnion.mpr ⟨k, mem_range.mpr (by omega), h⟩)

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion
