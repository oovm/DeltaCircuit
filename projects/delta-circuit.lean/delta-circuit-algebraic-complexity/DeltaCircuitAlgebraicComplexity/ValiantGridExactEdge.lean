import DeltaCircuitAlgebraicComplexity.ValiantPostponeCancellation

/-! At the origin every internal slot can be reached for free. The two
unit legs force equality in the lower test for every antipodal wire. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal Placement Placement.Directions

variable {d : ℕ} {K : Type} [Field K] {P : Cost (Arena d) K}
  {F : Gauge (Arena d) K} {c : ℝ}

theorem origin_read (d : ℕ) : read (0 : Grid d) = 0 := by
  funext i j
  unfold read
  split
  · split <;> rfl
  · rfl

theorem Tests.origin_route (t : Tests P) (p q : Port d) :
    (atGrid P 0).distance false (.inr p) (.inr q) ≤ 2 := by
  let R := atGrid P 0
  have free : R.val (array K (hub d false)) ≤ 0 := by
    have fits : ∀ k ∈ (Loop.trunk d).slots, k ≤ d := by simp [trunk_slots]
    have le := t.diagonal 0 (Loop.trunk d) fits
    rw [origin_read, width_origin, mul_zero] at le
    exact (shared P 0 false _).le.trans le
  have mid := (R.via_hub false (endpoint p) (endpoint q)).trans free
  have link (k : Port d) : R.distance false (.inl (endpoint k)) (.inr k) ≤ 1 := by
    have h := t.link 0 k
    rw [origin_read, length_origin] at h
    exact (shared P 0 false _).le.trans h
  have right := (R.triangle false (.inl (endpoint p)) (.inl (endpoint q)) (.inr q)).trans
    (add_le_add mid (link q))
  exact ((R.triangle false (.inr p) (.inl (endpoint p)) (.inr q)).trans
    (add_le_add ((R.symm _ _ _).le.trans (link p)) right)).trans_eq (by norm_num)

theorem Tests.exact_edge (t : Tests P) (e : Fin d) :
    bit P 0 (fun i => i = .inr (e,false) ∨ i = .inr (e,true)) = 2 := by
  refine le_antisymm ?_ (t.edge e)
  exact (shared P 0 false _).ge.trans (t.origin_route (e,false) (e,true))

theorem Tests.demand_value (hc : 0 < c) (t : Tests (F.cost c hc.le)) (e : Fin d) :
    F.val (demand K e) = Real.exp (2/c) := by
  have nz := signal_ne K (0 : Grid d)
    (s := fun i : Site d => i = .inr (e,false) ∨ i = .inr (e,true))
    ⟨.inr (e,false), Or.inl rfl⟩
  exact le_antisymm ((F.cost_le_iff hc nz).mp (t.exact_edge e).le)
    ((F.le_cost_iff hc nz).mp (t.edge e))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
