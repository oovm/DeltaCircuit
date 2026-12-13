import DeltaCircuitAlgebraicComplexity.ValiantGridExactDual

/-! Price the entire block before splitting it into edges. The target
loss is paid once per copy, while every supply stays at its list price. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal Placement Placement.Directions
variable {d n w : ℕ} {K : Type} [Field K] {c : ℝ} {F : Gauge (Arena d) K}

theorem log_block (F : Gauge (Arena d) K) (l : List (Fin d)) :
    0 < F.val (block K l) ∧
    Real.log (F.val (block K l)) = (l.map fun i => Real.log (F.val (demand K i))).sum := by
  induction l with
  | nil => simp [block,F.unit]
  | cons i l ih =>
    have hi : 0 < F.val (demand K i) := F.positive (signal_ne K (0 : Grid d)
      (s := fun j : Site d => j = .inr (i,false) ∨ j = .inr (i,true))
      ⟨.inr (i,false),Or.inl rfl⟩)
    rw [block,F.mul,Real.log_mul hi.ne' ih.1.ne',ih.2,List.map_cons,List.sum_cons]
    exact ⟨mul_pos hi ih.1,rfl⟩

theorem block_terminal_price (F : Gauge (Arena d) K) (hc : 0 < c) (w : ℕ) :
    (F.cost c hc.le).val (fixed 0 (equality d (Fin (2^w)) K)) =
      w * (c * Real.log (F.val (fullBlock d K))) := by
  let P := F.cost c hc.le
  rw [← common P 0,Cost.target_cost,fullBlock,(log_block F _).2,
    ← List.ofFn_id, List.map_ofFn,List.sum_ofFn,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  change (atGrid P 0).distance (0 : Fin (2^w)) (.inr (e,false)) (.inr (e,true)) = _
  rw [Cost.wire_bits]
  exact congrArg ((w:ℝ)*·) (shared P 0 false
    (fun i : Site d => i = .inr (e,false) ∨ i = .inr (e,true)))

theorem AdmissiblePrice.tree_bound (a : AdmissiblePrice c F) (hc : 0 < c)
    (size : 4^n ≤ d+1) (g : Group ℕ (Fin (2^w)) K)
    (ord : g.tree.slots.Perm (List.range (d+1))) :
    (F.cost c hc.le).val (fixed 0 (expose d 0 0 g)) ≤
      supply d w (stepSize d) (site g.tree n) g.tree := by
  let z := encode g.tree size
  let P := F.cost c hc.le
  rw [← common P z]
  apply decoder_le _ 0 0 g n ord
  apply calibrate g.tree size
  apply calibration_of_bits
  · intro s fits
    rw [shared]
    exact (F.cost_le_iff hc (signal_ne K z (member_exists s fits))).mpr
      (a (.diagonal z s fits) (Real.exp_pos _))
  · intro p
    apply (shared P z false _).le.trans
    exact (F.cost_le_iff hc (signal_ne K z
      (s := fun i : Site d => i = .inl (endpoint p) ∨ i = .inr p)
      ⟨.inr p,Or.inr rfl⟩)).mpr (a (.link z p) (Real.exp_pos _))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
