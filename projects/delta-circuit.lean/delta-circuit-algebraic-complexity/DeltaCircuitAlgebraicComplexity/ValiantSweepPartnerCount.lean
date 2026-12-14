import DeltaCircuitAlgebraicComplexity.ValiantSweepSourceFormula

/-! A zero sum constrains how many terms can be inexpensive negatives
of a single expensive term. The count is initially an equality in K. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {X Y J K : Type} [Field K] [Fintype J] {n : ℕ} {A : J → X → Y → K} {j : J}

def hardPartners (A : J → X → Y → K) (j : J) (n : ℕ) : Finset J :=
  (univ.erase j).filter (fun k => BoxHigh (A k) n)

theorem mem_hardPartners {k : J} :
    k ∈ hardPartners A j n ↔ k ≠ j ∧ BoxHigh (A k) n := by
  simp [hardPartners]

theorem box_partner_count (zero : ∀ x y, ∑ k, A k x y = 0)
    (first : BoxHigh (A j) (Fintype.card J * n))
    (cheap : ∀ k ∈ hardPartners A j n, ¬ BoxHigh (A j + A k) n) :
    ((hardPartners A j n).card : K) = 1 := by
  let S := univ.erase j
  let T := hardPartners A j n
  let B := fun k => if k ∈ T then A j + A k else A k
  have small (k) (hk : k ∈ S) : ∃ r, Separated (B k) r ∧ r ≤ n := by
    suffices ¬ BoxHigh (B k) n by
      by_contra miss
      exact this fun r hr => lt_of_not_ge fun h => miss ⟨r,hr,h⟩
    by_cases ht : k ∈ T
    · rw [show B k = A j + A k from ite_eq_left ht]
      exact cheap k ht
    rw [show B k = A k from ite_eq_right ht]
    exact fun high => ht (mem_hardPartners.mpr ⟨(mem_erase.mp hk).1,high⟩)
  choose! r cost cap using small
  have total (x y) : (∑ k ∈ S, B k x y) = ((T.card : K) - 1) * A j x y := by
    have z := sum_erase_add univ (fun k => A k x y) (mem_univ j)
    rw [zero] at z
    have rest : (∑ k ∈ S, A k x y) = -A j x y := eq_neg_of_add_eq_zero_left z
    have part : S.filter (· ∈ T) = T := by
      rw [filter_mem_eq_inter]
      exact inter_eq_right.mpr (filter_subset _ _)
    calc
      _ = ∑ k ∈ S, ((if k ∈ T then A j x y else 0) + A k x y) := by
        refine sum_congr rfl fun k _ => ?_
        by_cases h : k ∈ T <;> simp [B,h]
      _ = _ := by
        rw [sum_add_distrib,← sum_filter,part,sum_const,nsmul_eq_mul,rest,sub_mul,one_mul,sub_eq_add_neg]
  by_contra ne
  have nz : (T.card : K) - 1 ≠ 0 := sub_ne_zero.mpr ne
  have high : BoxHigh (fun x y => ∑ k ∈ S, B k x y) (Fintype.card J * n) := by
    apply box_one_factor first
      (Separated.single (fun _ : X => ((T.card : K) - 1)⁻¹) (fun _ : Y => (1 : K)))
    intro x y
    rw [total,mul_one,← mul_assoc,inv_mul_cancel₀ nz,one_mul]
  have le := sum_le_card_nsmul S r n cap
  rw [smul_eq_mul] at le
  exact (high _ (separated_batch S cost)).not_ge (le.trans (Nat.mul_le_mul_right _ (card_le_univ S)))

theorem box_partner_choice [CharZero K] (zero : ∀ x y, ∑ k, A k x y = 0)
    (first : BoxHigh (A j) (Fintype.card J * n)) :
    ∃ k ∈ hardPartners A j n, BoxHigh (A j + A k) n ∨ hardPartners A j n = {k} := by
  by_cases big : ∃ k ∈ hardPartners A j n, BoxHigh (A j + A k) n
  · obtain ⟨k,hk,high⟩ := big
    exact ⟨k,hk,.inl high⟩
  have eq := box_partner_count zero first (fun k hk high => big ⟨k,hk,high⟩)
  have size : (hardPartners A j n).card = 1 := by exact_mod_cast eq
  obtain ⟨k,hk⟩ := card_eq_one.mp size
  exact ⟨k,by rw [hk]; simp,.inr hk⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
