import DeltaCircuitAlgebraicComplexity.ValiantSweepPhysicalCuts

/-! Reduce unrestricted formulas to finitely many differently oriented readings of the same equality table. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Matrix
open scoped Classical

open Finset Live

variable {K Q J : Type} [Field K] {d m p w t : ℕ}

/-- This comparison concerns only a finite table of independent
equalities. No formula, partition tree or syntactic degree occurs. -/
def CutExpansion (K : Type) [Field K] (d m w p : ℕ) : Prop :=
  ∃ (F : Directions d m → Ports (Fin w) d → K) (R : Directions d m → ℕ),
    (∀ z, (if z.1 = z.2 then (1 : K) else 0) = ∑ v, F v z) ∧
    (∑ v, R v) < w^p ∧
    ∀ v, Separated (cutTable (routeSide v.val) (F v)) (R v)

theorem pack_formula {a b : Fin w}
    (small : Formula (entry K (List.range (d+1)) a b) (2^t))
    (long : 2^m < 2*(d+1)) (le : p ≤ m) (pos : 0 < w)
    (cheap : allowance d t < w^p) : CutExpansion K d m w p := by
  have few := cheap.trans_le (Nat.pow_le_pow_right pos le)
  rw [← Fintype.card_fin w] at few
  obtain ⟨c,g,ok,root,eq,low,_⟩ := formula_cross small long few
  obtain ⟨F,R,sum,total,price⟩ := pack_directions g (fun i => 2^(design i).bits)
    c root (m := m) (fun i => by rw [← across_card]; exact (ok i).2) low
  refine ⟨F,R,?_,total.trans_lt ((allowance_le d t).trans_lt cheap),price⟩
  intro z
  rw [sum,← eq,diagonal_input]
  by_cases h : z.1 = z.2 <;> simp [h]

/-- The exponent is fixed before the requested crossing count, the
chain length and the lower limit on the state alphabet. -/
theorem expansions_of_small (small : Chain.family K ∈ VF K) :
    ∃ p : ℕ, ∀ m d W : ℕ, p ≤ m → 2^m < 2*(d+1) →
      ∃ w : ℕ, W < w ∧ CutExpansion K d m w p := by
  obtain ⟨_,A,k,form⟩ := Chain.collapse small (Path.family_in_vbp K)
  refine ⟨8*k+1,fun m d W le long => ?_⟩
  obtain ⟨w,t,wide,fit,few⟩ := Live.scale A k d (8*k+1) W
  rw [Nat.choose_self,mul_one] at few
  let a : Fin w := ⟨0,by omega⟩
  obtain ⟨_,tr,cost⟩ := Path.project_formula (branch K (List.range (d+1)) a a) (form _)
  have bound : Formula (entry K (List.range (d+1)) a a) (2^t) := ⟨_,tr,cost.trans fit⟩
  exact ⟨w,wide,pack_formula bound long le (by omega) few⟩

theorem separation_of_cut_expansion (K : Type) [Field K]
    (hard : ∀ p : ℕ, ∃ m d W : ℕ, p ≤ m ∧ 2^m < 2*(d+1) ∧
      ∀ w > W, ¬ CutExpansion K d m w p) : VF K ⊂ VBP K := by
  apply (Chain.separation_iff K).mpr
  intro small
  obtain ⟨p,all⟩ := expansions_of_small small
  obtain ⟨m,d,W,le,long,exclude⟩ := hard p
  obtain ⟨w,hw,cheap⟩ := all m d W le long
  exact exclude w hw cheap

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
