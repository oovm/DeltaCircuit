import DeltaCircuitAlgebraicComplexity.ValiantNetworkFanout

/-! When all internal sites are placed at zero, the shared label
there costs nothing. Each of the 2d legs has unit length. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Mixed Terminal Placement Placement.Directions

variable {d w : ℕ} {K : Type} [Field K]

theorem width_origin (d : ℕ) (s : Profile ℕ) : width d 0 s = 0 := by
  have hp : peak d 0 s = fun _ => 0 := by
    funext x
    simp [peak, project]
  simp [width, hp]

theorem length_origin (u : ℝ) (p : Port d) : lengthAt d 0 u p = 1 := by
  have unit (e : Fin d) (σ : ℝ) (hs : σ^2 = 1) : leg d 0 e.val σ u = 1 := by
    have sq := leg_sq e.isLt 0 hs u
    simp [energy] at sq
    have nonneg : 0 ≤ leg d 0 e.val σ u := Real.sqrt_nonneg _
    exact sq.resolve_right (by linarith)
  rcases p with ⟨e, b⟩
  cases b
  · exact unit e (-1) (by norm_num)
  · exact unit e 1 (by norm_num)

theorem Calibration.fanout_le {P : Cost (Site d) K} {u : ℝ}
    (C : Calibration P w 0 u) :
    P.val (pad (0 : Fin (2^w)) (Network.diagonal K d (Fin (2^w)))) ≤ 2 * (d : ℝ) * w := by
  have free : P.val (array K (hub d (0 : Fin (2^w)))) ≤ 0 := by
    have h := C.diagonal w (Loop.trunk d) (by simp [trunk_slots])
    simpa only [hub, width_origin, mul_zero] using h
  refine (P.mono (fanout K d (0 : Fin (2^w)))).trans ((P.pair_le _ _).trans ?_)
  rw [legs, array_pack]
  have each (p : Port d) := C.link (0 : Fin (2^w)) p
  simp_rw [length_origin, mul_one] at each
  refine (add_le_add free ((P.bundle_le _).trans
    (Finset.sum_le_sum fun p _ => each p))).trans_eq ?_
  rw [zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have card : Fintype.card (Port d) = d * 2 := by simp [Port]
  rw [card]
  push_cast
  ring

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
