import DeltaCircuitAlgebraicComplexity.ValiantSweepWidePack

/-! The physical-cut expansion threshold is exactly the minimum total rank threshold. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Matrix
open scoped Classical

open Finset Live

variable {K Q J : Type} [Field K] {d m p w t : ℕ}

theorem wideRank_zero (fit : m ≤ d) :
    wideRank fit (0 : Ports (Fin w) d → K) = 0 := by
  let c : Side := fun i => decide (i % 2 = 0)
  have all : boundary c d = range d := by
    apply Finset.filter_true_of_mem
    intro i _
    simp [c,decide_eq_decide]
    omega
  have wide : m ≤ (boundary c d).card := by rw [all,card_range]; exact fit
  have z : WideSum m (0 : Ports (Fin w) d → K) 0 := WideSum.part wide Separated.zero
  exact Nat.eq_zero_of_le_zero (z.cap fit)

theorem wideRank_sum (fit : m ≤ d) (F : Directions d m → Ports (Fin w) d → K)
    (R : Directions d m → ℕ)
    (low : ∀ i, Separated (cutTable (routeSide i.val) (F i)) (R i)) :
    ∀ S : Finset (Directions d m), wideRank fit (∑ i ∈ S, F i) ≤ ∑ i ∈ S, R i := by
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty,wideRank_zero,le_refl]
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (wideRank_add fit _ _).trans
      (Nat.add_le_add ((WideSum.part i.property (low i)).cap fit) ih)

theorem expansion_iff_wideRank (fit : m ≤ d) :
    CutExpansion K d m w p ↔ wideRank fit (equalityTable K d w) < w^p := by
  constructor
  · rintro ⟨F,R,eq,cheap,low⟩
    have e : equalityTable K d w = ∑ v, F v := by
      funext z
      rw [Finset.sum_apply]
      exact eq z
    rw [e]
    exact (wideRank_sum fit F R low univ).trans_lt cheap
  · intro cheap
    obtain ⟨F,R,eq,total,low⟩ := (wideRank_spec fit (equalityTable K d w)).pack
    exact ⟨F,R,fun z => (eq z).symm,total.trans_lt cheap,low⟩

/-- The only missing estimate is on the minimum for the equality
table itself. Any unbounded exponent along suitable lengths suffices. -/
theorem separation_of_wideRank (K : Type) [Field K]
    (h : ∀ p : ℕ, ∃ m d W : ℕ, ∃ fit : m ≤ d, p ≤ m ∧ 2^m < 2*(d+1) ∧
      ∀ w > W, w^p ≤ wideRank fit (equalityTable K d w)) :
    VF K ⊂ VBP K := by
  apply separation_of_cut_expansion K
  intro p
  obtain ⟨m,d,W,fit,le,long,hard⟩ := h p
  exact ⟨m,d,W,le,long,fun w hw bad =>
    (not_lt_of_ge (hard w hw)) ((expansion_iff_wideRank fit).mp bad)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
