import DeltaCircuitAlgebraicComplexity.ValiantSweepFrequent
import DeltaCircuitAlgebraicComplexity.ValiantSpliceCriterion

/-! A single table of profiles is fixed before choosing the cut assignment
and the addresses to erase. Large polynomial slack makes each step of
the resulting walk frequent at a prescribed power of the width. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live Mixed Profile
open scoped Classical

variable {Q K : Type} [Field K] [Fintype Q] {d m n t : ℕ} {a b : Q}

def FrequentTable (K : Type) [Field K] (d m n t : ℕ) (a b : Q) : Prop :=
  (∃ c, Admits d m t c ∧ ∀ i, c i 0 = true) ∧
  ∃ g : Index d t → Ports Q d → K,
    (∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z) ∧
    (∀ i c, BlockCut.Respects c (design i).blocks →
      Separated (fun x y => g i (join c x y)) (2^(design i).bits)) ∧
    ∀ c, Admits d m t c → (∀ i, c i 0 = true) → StrongLink g c n

theorem formula_frequent [DecidableEq Q]
    (small : Formula (entry K (List.range (d+1)) a b) (2^t))
    (long : 2^m < 2*(d+1)) (hd : m ≤ d)
    (few : allowance d t + Fintype.card (Index d t) ^ 2 * n < Fintype.card Q ^ m) :
    FrequentTable K d m n t a b := by
  have rep := products_of_formula List.nodup_range (by simp) small
  obtain ⟨g,eq,low,_⟩ := of_products rep
    (show allowance d t < Fintype.card Q ^ m by omega)
  refine ⟨oriented t long,g,eq,low,fun c hc root => ?_⟩
  exact strong_link root (fun i => low i _ (hc i).1)
    (fun i => by rw [← across_card]; exact (hc i).2) eq hd
    (lt_of_le_of_lt (Nat.add_le_add_right (allowance_le d t) _) few)

theorem count_le (d t : ℕ) : Fintype.card (Index d t) ≤ allowance d t := by
  have le : (∑ _ : Index d t, 1) ≤ ∑ i : Index d t, 2^(design i).bits :=
    sum_le_sum (fun i _ => Nat.one_le_pow _ _ (by decide))
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one] using le.trans (allowance_le d t)

theorem reserve {w p h : ℕ} (wide : 2 ≤ w) (cheap : allowance d t < w^p) :
    allowance d t + Fintype.card (Index d t) ^ 2 * w^h < w^(p*2+h+1) := by
  have pos : 0 < w := by omega
  have cnt := (count_le d t).trans cheap.le
  have one : allowance d t < w^(p*2+h) :=
    cheap.trans_le (Nat.pow_le_pow_right pos (by omega))
  have two : Fintype.card (Index d t) ^ 2 * w^h ≤ w^(p*2+h) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cnt 2)
  rw [pow_succ]
  exact (Nat.add_lt_add_of_lt_of_le one two).trans_le (by
    rw [← Nat.mul_two]
    exact Nat.mul_le_mul_left _ wide)

/-- A collapse would supply these tables for every requested exponent
h, with one budget exponent k working for all lengths and widths. -/
theorem of_collapse (small : Chain.family K ∈ VF K) :
    ∃ k : ℕ, ∀ h d W : ℕ, let m := (8*k+1)*2+h+1
      m ≤ d → 2^m < 2*(d+1) →
        ∃ w t : ℕ, W < w ∧ allowance d t < w^(8*k+1) ∧
          ∀ a b : Fin w, FrequentTable K d m (w^h) t a b := by
  obtain ⟨_,A,k,form⟩ := Chain.collapse small (Path.family_in_vbp K)
  refine ⟨k,fun h d W hd long => ?_⟩
  obtain ⟨w,t,wide,fit,few⟩ := Live.scale A k d (8*k+1) (W+1)
  rw [Nat.choose_self,mul_one] at few
  refine ⟨w,t,by omega,few,fun a b => ?_⟩
  obtain ⟨_,tr,cost⟩ := Path.project_formula (branch K (List.range (d+1)) a b) (form _)
  have bound : Formula (entry K (List.range (d+1)) a b) (2^t) := ⟨_,tr,cost.trans fit⟩
  apply formula_frequent bound long hd
  rw [Fintype.card_fin w]
  exact reserve (h := h) (by omega) few

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
