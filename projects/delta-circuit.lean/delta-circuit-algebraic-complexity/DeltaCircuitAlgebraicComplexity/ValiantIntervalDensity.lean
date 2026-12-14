import DeltaCircuitAlgebraicComplexity.ValiantDenseAddresses
import DeltaCircuitAlgebraicComplexity.ValiantIntervalConflict

/-! Compare the very same list of interval partitions with the capacity
test and the count of distinct addresses requiring cancellation. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live
open Finset Mixed Profile EdgeProbe
open scoped Classical

variable {Q K : Type} [Field K] [Fintype Q] {a b : Q} {d m : ℕ}

theorem interval_density {u : IntervalTerms Q K d m}
    (ok : ∀ S i, Factored (layout S) (u S i))
    (eq : ∀ e, target K (List.range (d+1)) a b e = ∑ S, batch u S e)
    (hm : 3 ≤ m) (hd : m ≤ d) (wide : 4 * d.choose m * m.choose 3 ≤ Fintype.card Q) :
    ∃ A : Finset (Input Q), (∀ z ∈ A, Shared d m 3 (batch u) z ∧
      (faults d z).card ≤ m) ∧
      Fintype.card Q ^ (d+m-2) ≤ 8*(d.choose m)^2*A.card := by
  let _ : Nonempty Q := ⟨a⟩
  have parts (S : Breaks d m) : Partitioned d m (layout S) := by
    obtain ⟨order,ne,len⟩ := valid S
    exact ⟨order,ne,len.ge⟩
  choose c cut sets sub size using fun S => (parts S).test
  have low (S : Breaks d m) :
      Separated (view a b d (c S) (batch u S)) (Fintype.card Q ^ 2) := by
    have hv := product_view a b d (ok S) (cut S)
    rw [Fintype.card_fin] at hv
    exact hv
  have count : Fintype.card (Breaks d m) = d.choose m := by
    simp [Breaks,card_powersetCard]
  have cost : (∑ _ : Breaks d m, Fintype.card Q ^ 2) = d.choose m * Fintype.card Q ^ 2 := by
    rw [sum_const,card_univ,smul_eq_mul,count]
  have pos : 0 < ∑ _ : Breaks d m, Fintype.card Q ^ 2 := by
    rw [cost]
    exact Nat.mul_pos (Nat.choose_pos hd) (pow_pos Fintype.card_pos _)
  have budget : 4*(∑ _ : Breaks d m, Fintype.card Q ^ 2)*m.choose 3 ≤ Fintype.card Q ^ 3 := by
    rw [cost]
    calc
      _ = 4 * d.choose m * m.choose 3 * Fintype.card Q ^ 2 := by ring
      _ ≤ Fintype.card Q * Fintype.card Q ^ 2 := Nat.mul_le_mul_right _ wide
      _ = _ := by ring
  have le := dense (fun S => (size S).ge.trans (card_le_card (sub S))) low eq hm hd pos budget
  rw [count,cost] at le
  refine ⟨addresses a b d m 3 c (batch u),?_,?_⟩
  · intro z h
    obtain ⟨mem,big⟩ := mem_filter.mp h
    obtain ⟨S,_,hS⟩ := mem_biUnion.mp mem
    obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hS
    refine ⟨big,?_⟩
    rw [broken]
    apply (card_filter_le _ _).trans
    rw [across_card]
    exact (card_le_card ((list_of_breaks S).choose_spec.2.2.2 _ (cut S))).trans
      (mem_powersetCard.mp S.property).2.le
  · apply Nat.le_of_mul_le_mul_right _ (pow_pos (Fintype.card_pos (α := Q)) 2)
    rw [← pow_add,Nat.sub_add_cancel (by omega : 2 ≤ d+m)]
    exact le.trans (le_of_eq (by ring))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live
