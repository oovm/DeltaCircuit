import DeltaCircuitAlgebraicComplexity.ValiantGridBranchRate

/-! A finite derivation varies continuously in the redemption price.
Safety at every smaller positive price therefore includes the endpoint. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Pricing Filter Topology
variable {d : ℕ} {K : Type} [Field K] {c r p : ℝ} {x y : Format (Arena d) K}

theorem trade_curve (der : Derives (trades c x p) y r) :
    ∃ f : ℝ → ℝ, ContinuousAt f p ∧ f p = r ∧
      ∀ q : ℝ, 0 < q → Derives (trades c x q) y (f q) := by
  induction der with
  | @bound a b hb h =>
    change Trade c x p (.bound a b hb) at h
    cases h with
    | purchase h => exact ⟨fun _ => b,continuousAt_const,rfl,
        fun _ _ => .bound (Trade.purchase h)⟩
  | @scale a b k hk t h _ ih =>
    obtain ⟨f,cont,eq,all⟩ := ih
    change Trade c x p (.scale a b k hk) at h
    cases h with
    | purchase m =>
      exact ⟨fun q => k*f q,continuousAt_const.mul cont,congrArg (k*·) eq,
        fun q hq => .scale (Trade.purchase m) (all q hq)⟩
    | redeem hp =>
      exact ⟨fun q => q⁻¹*f q,(continuousAt_id.inv₀ hp.ne').mul cont,congrArg (p⁻¹*·) eq,
        fun q hq => .scale (Trade.redeem hq b) (all q hq)⟩
  | @add a b e t u h _ _ ih jh =>
    obtain ⟨f,cf,ef,af⟩ := ih
    obtain ⟨g,cg,eg,ag⟩ := jh
    change Trade c x p (.add a b e) at h
    cases h with
    | purchase m =>
      exact ⟨fun q => f q+g q,cf.add cg,congrArg₂ (·+·) ef eg,
        fun q hq => .add (Trade.purchase m) (af q hq) (ag q hq)⟩

theorem PowerFloor.safe_endpoint (h : PowerFloor c x p) (hp : 0 < p) :
    Safe (trades c x p) (oneBox (Arena d) K) := by
  intro r der
  obtain ⟨f,cont,rfl,all⟩ := trade_curve der
  apply ge_of_tendsto (cont.continuousWithinAt (s := Set.Iio p))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hp)] with q hq hpos
  exact h.safe_below hpos hq _ (all q hpos)

theorem exact_power_dual (hp : 0 < p) :
    PowerFloor c x p ↔ ∃ F : Gauge (Arena d) K, AdmissiblePrice c F ∧ p ≤ F.val x :=
  ⟨fun h => price_of_safe hp (h.safe_endpoint hp),fun ⟨_,a,b⟩ => a.floor hp b⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
