import DeltaCircuitAlgebraicComplexity.ValiantSweepRigidBoxFormula

/-! Multiplication by a separated factor cannot increase the budget.
In a zero sum we can erase a cancelling pair before charging the rest. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {X Y J K : Type} [Field K] {n : ℕ} {F U V : X → Y → K}

theorem box_one_factor (high : BoxHigh F n) (one : Separated U 1)
    (eq : ∀ x y, F x y = U x y * V x y) : BoxHigh V n := by
  intro r low
  have prod := one.mul low
  rw [one_mul] at prod
  have same : F = fun x y => U x y * V x y := funext fun x => funext (eq x)
  rw [same] at high
  exact high r prod

theorem box_high_neg (high : BoxHigh F n) (cancel : ∀ x y, F x y + V x y = 0) :
    BoxHigh V n := by
  apply box_one_factor high (Separated.single (fun _ : X => (-1 : K)) (fun _ : Y => (1 : K)))
  intro x y
  rw [mul_one,neg_one_mul]
  exact eq_neg_of_add_eq_zero_left (cancel x y)

theorem box_fourth [Fintype J] {A : J → X → Y → K} {i j k : J}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (zero : ∀ x y, ∑ s, A s x y = 0)
    (high : BoxHigh (A i) (Fintype.card J * n))
    (cancel : ∀ x y, A j x y + A k x y = 0) :
    ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k ∧ BoxHigh (A l) n := by
  let S := ((univ.erase i).erase j).erase k
  have rep (x y) : ∑ v ∈ univ.erase i, A v x y = ∑ v ∈ S, A v x y := by
    have hj : j ∈ univ.erase i := mem_erase.mpr ⟨ij.symm,mem_univ _⟩
    have hk : k ∈ (univ.erase i).erase j :=
      mem_erase.mpr ⟨jk.symm,mem_erase.mpr ⟨ik.symm,mem_univ _⟩⟩
    rw [← sum_erase_add _ (fun v => A v x y) hj,← sum_erase_add _ (fun v => A v x y) hk,
      add_assoc,add_comm (A k x y),cancel,add_zero]
  by_contra no
  have small (l) (hl : l ∈ S) : ∃ r, Separated (A l) r ∧ r ≤ n := by
    obtain ⟨lk,h⟩ := mem_erase.mp hl
    obtain ⟨lj,h'⟩ := mem_erase.mp h
    by_contra miss
    exact no ⟨l,(mem_erase.mp h').1,lj,lk,fun r hr => lt_of_not_ge (fun h => miss ⟨r,hr,h⟩)⟩
  choose! r cost cap using small
  have gap := box_cancel_budget zero high S A rep cost
  have le := sum_le_card_nsmul S r n cap
  rw [smul_eq_mul] at le
  exact gap.not_ge (le.trans (Nat.mul_le_mul_right _ (card_le_univ S)))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
