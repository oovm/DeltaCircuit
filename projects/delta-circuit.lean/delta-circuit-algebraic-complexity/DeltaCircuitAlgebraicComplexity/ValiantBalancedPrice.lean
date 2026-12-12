import DeltaCircuitAlgebraicComplexity.ValiantTerminalTable

/-! A binary sum estimate only needs to be applied to nonzero partial
sums. This permits complete cancellation, repeated terms and empty
branches in the balanced decomposition. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Terminal

variable {V A : Type} [AddCommMonoid V]

def BinaryBound (price : V → ℝ) (B : ℝ) : Prop :=
  ∀ x y : V, x ≠ 0 → y ≠ 0 → x+y ≠ 0 →
    price (x+y) ≤ max (price x) (price y) + B

namespace BinaryBound

variable {price : V → ℝ} {B : ℝ}

theorem select (bound : BinaryBound price B) (pos : 0 ≤ B)
    (x y : V) (nz : x+y ≠ 0) :
    (x ≠ 0 ∧ price (x+y) ≤ price x + B) ∨
    (y ≠ 0 ∧ price (x+y) ≤ price y + B) := by
  by_cases hx : x = 0
  · subst x
    rw [zero_add] at nz ⊢
    exact .inr ⟨nz, le_add_of_nonneg_right pos⟩
  by_cases hy : y = 0
  · subst y
    rw [add_zero]
    exact .inl ⟨hx, le_add_of_nonneg_right pos⟩
  have le := bound x y hx hy nz
  rcases le_total (price x) (price y) with h | h
  · rw [max_eq_right h] at le
    exact .inr ⟨hy, le⟩
  · rw [max_eq_left h] at le
    exact .inl ⟨hx, le⟩

theorem witness (bound : BinaryBound price B) (pos : 0 ≤ B)
    (f : A → V) (r : ℕ) (xs : List A) (count : xs.length ≤ 2^r)
    (nz : (xs.map f).sum ≠ 0) :
    ∃ x ∈ xs, f x ≠ 0 ∧ price (xs.map f).sum ≤ price (f x) + B*r := by
  induction r generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at nz
    | cons x xs =>
      have empty : xs = [] := List.eq_nil_of_length_eq_zero (by
        rw [List.length_cons, pow_zero] at count
        omega)
      subst xs
      simp_all
  | succ r ih =>
    let l := xs.take (2^r)
    let u := xs.drop (2^r)
    have split : l ++ u = xs := List.take_append_drop _ _
    have eq : (xs.map f).sum = (l.map f).sum + (u.map f).sum := by
      rw [← List.sum_append, ← List.map_append, split]
    have ll : l.length ≤ 2^r := by simp [l]
    have ul : u.length ≤ 2^r := by
      rw [pow_succ] at count
      rw [show u.length = xs.length - 2^r from List.length_drop]
      omega
    rw [eq] at nz ⊢
    rcases bound.select pos _ _ nz with ⟨ne, le⟩ | ⟨ne, le⟩
    · obtain ⟨x, hx, hn, hp⟩ := ih l ll ne
      refine ⟨x, split ▸ List.mem_append_left u hx, hn, ?_⟩
      rw [Nat.cast_succ, mul_add, mul_one]
      linarith
    · obtain ⟨x, hx, hn, hp⟩ := ih u ul ne
      refine ⟨x, split ▸ List.mem_append_right l hx, hn, ?_⟩
      rw [Nat.cast_succ, mul_add, mul_one]
      linarith

end BinaryBound
end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Terminal
