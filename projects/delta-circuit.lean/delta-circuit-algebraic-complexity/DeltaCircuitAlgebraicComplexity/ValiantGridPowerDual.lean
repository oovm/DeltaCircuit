import DeltaCircuitAlgebraicComplexity.ValiantGridRedemptionBound

/-! The exponential rate of all powers has a dual description by one
multiplicative gauge, up to any strictly smaller positive rate. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Pricing
variable {d : ℕ} {K : Type} [Field K] {c r p t : ℝ}
  {x y : Format (Arena d) K} {F : Gauge (Arena d) K}

def AdmissiblePrice (c : ℝ) (F : Gauge (Arena d) K) : Prop :=
  ∀ ⦃a k⦄, Supply d K c a k → 0 < k → F.val a ≤ k

theorem PowerFloor.safe_below (floor : PowerFloor c x t) (hp : 0 < p) (lt : p < t) :
    Safe (trades c x p) (oneBox (Arena d) K) := by
  obtain ⟨S,low,upper⟩ := floor.seed
  intro r der
  by_contra! small
  obtain ⟨C,_,est⟩ := redemption_estimate hp upper der
  have bound := prefix_escape (S := S) (x := x) hp small C
    (fun n B cap => (S.raw_unit _).symm.le.trans (est n B cap))
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C/(1-r)) ((one_lt_div hp).mpr lt)
  rw [div_pow,lt_div_iff₀ (pow_pos hp n)] at hn
  exact hn.not_ge ((low n).trans (bound n))

theorem price_of_safe (hp : 0 < p) (safe : Safe (trades c x p) (oneBox (Arena d) K)) :
    ∃ F : Gauge (Arena d) K, AdmissiblePrice c F ∧ p ≤ F.val x := by
  let S := trades_extend.seed safe
  have ok : ∀ q ∈ trades c x p, Rule.holds S.val q := trades_extend.seed_valid safe
  obtain ⟨F,hF⟩ := S.extract_gauge
  refine ⟨F,?_,Seed.transfer_lower hF x ?_⟩
  · intro a k h pos
    exact Seed.transfer_upper hF a (fun z => ok _ (Trade.purchase (.buy h pos z)))
  · intro z
    exact (le_inv_mul_iff₀ hp).mp (ok _ (Trade.redeem hp z))

theorem PowerFloor.dual (floor : PowerFloor c x t) (hp : 0 < p) (lt : p < t) :
    ∃ F : Gauge (Arena d) K, AdmissiblePrice c F ∧ p ≤ F.val x :=
  price_of_safe hp (floor.safe_below hp lt)

theorem AdmissiblePrice.upper (price : AdmissiblePrice c F)
    (h : Forward d K c x r) : F.val x ≤ r := by
  induction h with
  | leaf b => exact b.valid F.seed
  | @map a b r _ f ih =>
    let := a.finite
    let := b.finite
    exact (F.mono (x := a.data) (y := b.data) f).trans ih
  | @buy a b r k _ h ih =>
    have pos : 0 < k := by cases h <;> exact Real.exp_pos _
    rw [F.mul,mul_comm]
    exact mul_le_mul (price h pos) ih (F.seed.nonneg a) pos.le
  | @sum A _ a b _ _ _ _ i j => exact (F.add a b).trans (add_le_add i j)

theorem AdmissiblePrice.floor (price : AdmissiblePrice c F) (hp : 0 < p)
    (low : p ≤ F.val x) : PowerFloor c x p := by
  intro n r exp
  have val : F.val (copies x n) = F.val x ^ n := by
    clear exp
    induction n with
    | zero => rw [copies,F.unit,pow_zero]
    | succ n ih => rw [copies,F.mul,ih,pow_succ']
  exact (pow_le_pow_left₀ hp.le low n).trans (val.ge.trans (price.upper
    (expanded_iff_forward.mp exp)))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
