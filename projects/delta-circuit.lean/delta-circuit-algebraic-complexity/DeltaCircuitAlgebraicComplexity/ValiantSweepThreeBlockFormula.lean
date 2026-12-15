import DeltaCircuitAlgebraicComplexity.ValiantSweepThreeBlocks

/-! Fix the expansion before choosing the three directions. Whole
subtotals with equal cut predicates are charged by their own sizes. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {Q K : Type} [Field K] [Fintype Q] {d p h t w : ℕ} {a b : Q}

theorem block_gap {G : ℕ} (large : 50 < w) (few : G ≤ w^p) (h : ℕ) :
    50 * (G * w^h)^8 < w^((p+h)*8+1) := by
  calc
    _ ≤ 50 * (w^p * w^h)^8 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ few) 8)
    _ < w * (w^p * w^h)^8 := Nat.mul_lt_mul_of_pos_right large (by positivity)
    _ = _ := by rw [← pow_add,← pow_mul,mul_comm,← pow_succ]

def BlockTest (K : Type) [Field K] (d p h t : ℕ) (a b : Q) : Prop :=
  ∃ f : Atom d t → Ports Q d → K, Pure f ∧
    (∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, f i z) ∧
    ∀ c e : Side, c 0 = true → (p+h)*8+1 ≤ (boundary c d).card →
      (p+h)*8+1 ≤ (boundary e d).card → (p+h)*8+1 ≤ (boundary (turnCut c e) d).card →
      ∃ j, ¬ ThreeRead c e ((sameBlock j).card * Fintype.card Q ^ h)
          (subtotal f (sameBlock j)) ∧
        ∀ u, Fits j u →
          h < transfer d c u ∧ h < transfer d e u ∧ h < transfer d (turnCut c e) u

theorem formula_block_test [DecidableEq Q]
    (small : Formula (entry K (List.range (d+1)) a b) (2^t))
    (large : 50 < Fintype.card Q) (few : allowance d t ≤ Fintype.card Q ^ p)
    (hd : (p+h)*8+1 ≤ d) : BlockTest K d p h t a b := by
  obtain ⟨f,pure,eq⟩ := atom_expansion (products_of_formula List.nodup_range (by simp) small)
  exact ⟨f,pure,eq,fun _ _ root mid left right =>
    three_blocks_share pure root mid left right hd eq
      (block_gap large ((atom_count d t).trans few) h)⟩

theorem collapse_block_test (small : Chain.family K ∈ VF K) :
    ∃ k : ℕ, ∀ h d W : ℕ, let p := 8*k+1
      2*((p+h)*8+1) ≤ d →
        (∃ c e, WideTriple d c e) ∧
        ∃ w t : ℕ, W+50 < w ∧ allowance d t < w^p ∧
          ∀ a b : Fin w, BlockTest K d p h t a b := by
  obtain ⟨_,A,k,form⟩ := Chain.collapse small (Path.family_in_vbp K)
  refine ⟨k,fun h d W hd => ⟨wide_triple_exists d,?_⟩⟩
  obtain ⟨w,t,wide,fit,few⟩ := Live.scale A k d (8*k+1) (W+50)
  rw [Nat.choose_self,mul_one] at few
  refine ⟨w,t,wide,few,fun a b => ?_⟩
  obtain ⟨_,tr,cost⟩ := Path.project_formula (branch K (List.range (d+1)) a b) (form _)
  have bound : Formula (entry K (List.range (d+1)) a b) (2^t) := ⟨_,tr,cost.trans fit⟩
  apply formula_block_test bound
  · rw [Fintype.card_fin]; omega
  · rw [Fintype.card_fin]; exact few.le
  · omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
