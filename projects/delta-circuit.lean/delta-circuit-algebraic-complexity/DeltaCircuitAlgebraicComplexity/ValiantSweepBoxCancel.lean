import DeltaCircuitAlgebraicComplexity.ValiantSweepOffRectangle

/-! Work on the very same wrong rectangle. The cost of a partner
must also be paid by every representation of the remaining sum. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {I J X Y Q K : Type} [Field K] [Fintype J] {d n : ℕ} {a b : Q}
  {g : J → Ports Q d → K} {c : Side} {F : J → X → Y → K} {j : J}

def boxRow (g : J → Ports Q d → K) (i : J) (c : Side) (L T : Ports Q d → Prop)
    (j : J) := masked L T (fun x y => (g i * g j) (join c x y))

theorem quiet_box_sum
    (quiet : ∀ z, Off z → ∑ i, g i z = 0)
    {L T : Ports Q d → Prop} (off : ∀ x y, L x → T y → Off (join c x y))
    (i : J) (x y : Ports Q d) : ∑ j, boxRow g i c L T j x y = 0 := by
  by_cases inside : L x ∧ T y
  · have bad := off x y inside.1 inside.2
    simp only [boxRow,masked,ite_eq_left inside,Pi.mul_apply,← mul_sum,quiet _ bad,mul_zero]
  · simp [boxRow,masked,inside]

theorem box_zero_sum
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, g i z)
    {L T : Ports Q d → Prop} (off : ∀ x y, L x → T y → Off (join c x y))
    (i : J) (x y : Ports Q d) : ∑ j, boxRow g i c L T j x y = 0 := by
  have quiet (z) (bad : Off z) : ∑ i, g i z = 0 := by
    rw [← eq,diagonal_input,ite_eq_right bad]
  exact quiet_box_sum quiet off i x y

theorem box_cancel_budget (zero : ∀ x y, ∑ k, F k x y = 0) (high : BoxHigh (F j) n)
    (S : Finset I) (U : I → X → Y → K) {r : I → ℕ}
    (rep : ∀ x y, ∑ k ∈ univ.erase j, F k x y = ∑ i ∈ S, U i x y)
    (cost : ∀ i ∈ S, Separated (U i) (r i)) : n < ∑ i ∈ S, r i := by
  have neg := Separated.single (fun _ : X => (-1 : K)) (fun _ : Y => (1 : K))
  have low := neg.mul (separated_batch S cost)
  have same : (fun x y => (-1 : K) * 1 * ∑ i ∈ S, U i x y) = F j := by
    funext x y
    have z := sum_erase_add univ (fun k => F k x y) (mem_univ j)
    rw [zero,rep] at z
    rw [mul_one,neg_one_mul]
    exact neg_eq_of_add_eq_zero_right z
  rw [one_mul] at low
  apply high
  rw [← same]
  exact low

theorem box_second_partner (zero : ∀ x y, ∑ k, F k x y = 0)
    (high : BoxHigh (F j) (Fintype.card J * n)) :
    ∃ k, k ≠ j ∧ BoxHigh (F k) n := by
  by_contra no
  let S := univ.erase j
  have small (k : J) (hk : k ∈ S) : ∃ r, Separated (F k) r ∧ r ≤ n := by
    by_contra miss
    exact no ⟨k,(mem_erase.mp hk).1,fun r hr => lt_of_not_ge (fun h => miss ⟨r,hr,h⟩)⟩
  choose! r cost cap using small
  have gap := box_cancel_budget zero high S F (fun _ _ => rfl) cost
  have le := sum_le_card_nsmul S r n cap
  rw [smul_eq_mul] at le
  exact gap.not_ge (le.trans (Nat.mul_le_mul_right _ (card_le_univ S)))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
