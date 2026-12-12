import DeltaCircuitAlgebraicComplexity.ValiantGridExactEdge

/-! The forward criterion is equivalent to the original one. Adding
full-price target wires to the supply list imposes no new hypothesis. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Pricing Mixed Terminal Placement

variable {d : ℕ} {K : Type} [Field K] {c p r : ℝ}
  {F : Gauge (Arena d) K} {x : Format (Arena d) K}

theorem Targets.value (h : Targets d K c x p) (hc : 0 < c)
    (t : Tests (F.cost c hc.le)) : F.val x = p := by
  induction h with
  | empty => exact F.unit
  | single e => exact t.demand_value hc e
  | pair _ _ i j => rw [F.mul, i, j]

theorem Supply.upper (h : Supply d K c x p) (hc : 0 < c)
    (t : Tests (F.cost c hc.le)) : F.val x ≤ p := by
  cases h with
  | target e => exact (t.demand_value hc e).le
  | diagonal g s fits =>
    exact (F.cost_le_iff hc (signal_ne K g (member_exists s fits))).mp (t.diagonal g s fits)
  | link g a =>
    exact (F.cost_le_iff hc (signal_ne K g
      (s := fun i : Site d => i = .inl (endpoint a) ∨ i = .inr a)
      ⟨.inr a, Or.inr rfl⟩)).mp (t.link g a)

theorem Forward.upper (h : Forward d K c x r) (hc : 0 < c)
    (t : Tests (F.cost c hc.le)) : F.val x ≤ r := by
  induction h with
  | leaf b => exact b.valid F.seed
  | @map a b r _ f ih =>
    let := a.finite
    let := b.finite
    exact (F.mono (x := a.data) (y := b.data) f).trans ih
  | @buy a b r k _ h ih =>
    rw [F.mul, mul_comm]
    exact mul_le_mul (h.upper hc t) ih (F.seed.nonneg a)
      ((F.seed.nonneg b).trans (h.upper hc t))
  | @sum A _ a b _ _ _ _ i j => exact (F.add a b).trans (add_le_add i j)

theorem forward_iff_gauge (hc : 0 < c) :
    ForwardBound d K c ↔ ∃ F : Gauge (Arena d) K, Tests (F.cost c hc.le) := by
  constructor
  · exact fun h => (seed_iff_gauge hc).mp (safe_iff_seed.mp h.safe)
  · rintro ⟨F,t⟩ x p r a h
    exact (a.value hc t).ge.trans (h.upper hc t)

theorem forward_iff_safe (hc : 0 < c) :
    ForwardBound d K c ↔ Safe (rules d K c) (oneBox (Arena d) K) :=
  (forward_iff_gauge hc).trans ((safe_iff_seed.trans (seed_iff_gauge hc)).symm)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
