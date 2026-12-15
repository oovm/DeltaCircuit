import DeltaCircuitAlgebraicComplexity.ValiantSweepTwoCenters

/-! A two-site price comparison suffices for the unrestricted formula separation. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Matrix
open scoped Classical

open Finset Live

variable {K Q J : Type} [Field K] {d m p w t : ℕ}

/-- Rates are normalized per alphabet symbol. Only ordinary addition
at the original placement and transport to two centers are tested. -/
structure TwoSitePrice (K : Type) [Field K] (d n w : ℕ) where
  price : (Ports (Fin w) d → K) → ℝ
  premium : ℝ
  nonneg : 0 ≤ premium
  loss : premium * d ≤ 1
  binary : Terminal.BinaryBound price premium
  equalities : 8*(d:ℝ)^2 ≤ price (equalityTable K d w)
  transport : ∀ (c : Side) (f : Ports (Fin w) d → K) (r j : ℕ),
    f ≠ 0 → n^2 ≤ (boundary c d).card → Separated (cutTable c f) r → r ≤ w^j →
    price f ≤ travel d n + 4*(n:ℝ)*j

theorem TwoSitePrice.exclude (P : TwoSitePrice K d (spanSize p) w)
    (fit : (spanSize p)^2 ≤ d) (hw : 0 < w) :
    ¬ CutExpansion K d ((spanSize p)^2) w p := by
  intro h
  obtain ⟨f,c,r,nz,near,wide,small,low⟩ := h.expensive P.price P.binary P.nonneg hw
  have upper := P.transport c f r p nz wide low small.le
  exact (not_le_of_gt (travel_gap fit))
    (P.equalities.trans (near.trans (add_le_add upper P.loss)))

/-- For each exponent the dimension can be fixed before choosing
the state width. A price on just this finite table suffices. -/
theorem separation_of_two_sites (K : Type) [Field K]
    (h : ∀ p : ℕ, ∃ d W : ℕ, (spanSize p)^2 ≤ d ∧ 2^((spanSize p)^2) < 2*(d+1) ∧
      ∀ w > W, Nonempty (TwoSitePrice K d (spanSize p) w)) :
    VF K ⊂ VBP K := by
  apply separation_of_cut_expansion K
  intro p
  obtain ⟨d,W,fit,long,prices⟩ := h p
  have le : p ≤ (spanSize p)^2 := by unfold spanSize; nlinarith
  refine ⟨_,d,W,le,long,fun w hw => ?_⟩
  obtain ⟨P⟩ := prices w hw
  exact P.exclude fit (by omega)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
