import DeltaCircuitAlgebraicComplexity.ValiantSweepTransfer

/-! Only batches that survive on actual port assignments pay a cost.
Groups are allowed to cancel internally before choosing any region. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Mixed Profile
open scoped Classical

variable {J Q K : Type} [Field K] [Fintype J] [Fintype Q]
  {d m : ℕ} {a b : Q} {r : J → ℕ}

def support (g : J → Ports Q d → K) := univ.filter fun j => g j ≠ 0

theorem support_bound (g : J → Ports Q d → K)
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z)
    (c : ↥(support g) → Side) (level : ↥(support g) → ℕ)
    (ord : Ordered d c level)
    (cost : ∀ j : ↥(support g), Separated (fun x y => g j.val (join (c j) x y)) (r j.val))
    (large : ∀ j, m ≤ (boundary (c j) d).card) :
    Fintype.card Q ^ m ≤ ∑ j ∈ support g, r j := by
  have restricted (z) : target K (List.range (d+1)) a b (input a b z) =
      ∑ j : ↥(support g), g j.val z := by
    rw [eq,sum_coe_sort (support g) (fun j => g j z)]
    symm
    apply sum_subset (subset_univ _)
    intro j hj miss
    have hz : g j = 0 := by
      by_contra ne
      exact miss (mem_filter.mpr ⟨hj,ne⟩)
    rw [hz,Pi.zero_apply]
  have bound := weighted (fun j : ↥(support g) => g j.val) (fun j => r j.val) ord cost restricted
  let _ : Nonempty Q := ⟨a⟩
  have pos := Fintype.card_pos (α := Q)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos d)
  apply (Nat.mul_le_mul_left _ bound).trans
  rw [mul_sum,← sum_coe_sort (support g) r,sum_mul]
  apply sum_le_sum
  intro i _
  have size : (boundary (c i) d).card ≤ d :=
    (card_filter_le _ _).trans (card_range d).le
  have ge := large i
  rw [mul_left_comm,← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by omega))

theorem is_overlapping (g : J → Ports Q d → K)
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z)
    (c : ↥(support g) → Side) (level : ↥(support g) → ℕ)
    (cost : ∀ j : ↥(support g), Separated (fun x y => g j.val (join (c j) x y)) (r j.val))
    (large : ∀ j, m ≤ (boundary (c j) d).card)
    (small : (∑ j ∈ support g, r j) < Fintype.card Q ^ m) :
    ∃ i j, i ≠ j ∧ level i ≤ level j ∧
      ¬ Within d (c i) (c j) ∧ ¬ Separate d (c i) (c j) := by
  by_contra! no
  apply small.not_ge
  apply support_bound g eq c level _ cost large
  intro i j ne le
  exact or_iff_not_imp_left.mpr (no i j ne le)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
