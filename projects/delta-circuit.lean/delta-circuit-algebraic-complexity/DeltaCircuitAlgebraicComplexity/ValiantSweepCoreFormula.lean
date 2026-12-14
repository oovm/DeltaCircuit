import DeltaCircuitAlgebraicComplexity.ValiantSweepCoreCross

/-! A polynomial-size formula would yield a single core of its actual
profile functions before any cut is assigned. Every nontrivial bipartition
of this core must cancel at many distinct, distant port assignments. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live Mixed Profile
open scoped Classical

variable {Q K : Type} [Field K] [Fintype Q] {d m n k t : ℕ} {a b : Q}

def CoreTable (K : Type) [Field K] (d m k n t : ℕ) (a b : Q) : Prop :=
  (∃ c, Admits d m t c ∧ ∀ i, c i 0 = true) ∧
  ∃ (g : Index d t → Ports Q d → K) (S : Finset (Index d t)),
    (∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z) ∧
    (∀ i c, BlockCut.Respects c (design i).blocks →
      Separated (fun x y => g i (join c x y)) (2^(design i).bits)) ∧
    FarTight g k n S ∧
    ∀ c, Admits d m t c → (∀ i, c i 0 = true) → Meets S d c

theorem formula_core [DecidableEq Q]
    (small : Formula (entry K (List.range (d+1)) a b) (2^t))
    (long : 2^m < 2*(d+1)) (hd : m ≤ d) (base : allowance d t < Fintype.card Q ^ m)
    (few : charge (Fintype.card Q) d k * allowance d t +
      Fintype.card (Index d t) ^ 2 * n < Fintype.card Q ^ m) :
    CoreTable K d m k n t a b := by
  have rep := products_of_formula List.nodup_range (by simp) small
  obtain ⟨g,eq,low,_⟩ := of_products rep base
  let r := fun i : Index d t => charge (Fintype.card Q) d k * 2^(design i).bits
  have budget : (∑ i, r i) + Fintype.card (Index d t) ^ 2 * n < Fintype.card Q ^ m := by
    unfold r
    rw [← mul_sum]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ (allowance_le d t)) _).trans_lt few
  obtain ⟨S,ok,tight⟩ := core_exists (start_core (screened_eq k eq) hd budget)
  refine ⟨oriented t long,g,S,eq,low,unscreen tight,fun c hc root => ?_⟩
  exact must_cross a ok root (fun i => (sieve_cost K (c i) d k).mul (low i _ (hc i).1))
    (fun i => by rw [← across_card]; exact (hc i).2)

def spanNeeded (p k h : ℕ) := max (k+1+p) (p*2+h) + 1

theorem core_budget {w p h : ℕ} (wide : 2 ≤ w) (room : 2^d ≤ w)
    (cheap : allowance d t < w^p) (k : ℕ) :
    charge w d k * allowance d t + Fintype.card (Index d t) ^ 2 * w^h <
      w^spanNeeded p k h := by
  have pos : 0 < w := by omega
  let M := max (k+1+p) (p*2+h)
  have test : charge w d k ≤ w^(k+1) := by
    rw [pow_succ']
    exact (charge_le pos d k).trans (Nat.mul_le_mul_right _ room)
  have first : charge w d k * allowance d t < w^M := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right pos (le_max_left _ _))
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ test).trans_lt
      (Nat.mul_lt_mul_of_pos_left cheap (pow_pos pos _))
  have second : Fintype.card (Index d t) ^ 2 * w^h ≤ w^M := by
    apply le_trans _ (Nat.pow_le_pow_right pos (le_max_right _ _))
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ((count_le d t).trans cheap.le) 2)
  unfold spanNeeded
  rw [pow_succ]
  exact (Nat.add_lt_add_of_lt_of_le first second).trans_le (by
    rw [← Nat.mul_two]
    exact Nat.mul_le_mul_left _ wide)

theorem collapse_core (small : Chain.family K ∈ VF K) :
    ∃ l : ℕ, ∀ k h d W : ℕ, let m := spanNeeded (8*l+1) k h
      m ≤ d → 2^m < 2*(d+1) →
        ∃ w t : ℕ, W < w ∧ allowance d t < w^(8*l+1) ∧
          ∀ a b : Fin w, CoreTable K d m k (w^h) t a b := by
  obtain ⟨_,A,l,form⟩ := Chain.collapse small (Path.family_in_vbp K)
  refine ⟨l,fun k h d W hd long => ?_⟩
  obtain ⟨w,t,wide,fit,few⟩ := Live.scale A l d (8*l+1) (W+2^d+1)
  have two_pos : 0 < (2 : ℕ)^d := by positivity
  rw [Nat.choose_self,mul_one] at few
  refine ⟨w,t,by omega,few,fun a b => ?_⟩
  obtain ⟨_,tr,cost⟩ := Path.project_formula (branch K (List.range (d+1)) a b) (form _)
  have bound : Formula (entry K (List.range (d+1)) a b) (2^t) := ⟨_,tr,cost.trans fit⟩
  apply formula_core bound long hd
  · rw [Fintype.card_fin]
    exact few.trans_le (Nat.pow_le_pow_right (by omega) (by unfold spanNeeded; omega))
  · rw [Fintype.card_fin w]
    exact core_budget (h := h) (by omega) (by omega) few k

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
