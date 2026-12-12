import DeltaCircuitAlgebraicComplexity.ValiantGridSignalToll

/-! We use the two logarithmic ranks only within a product. After
local decoding, both dominate the logarithm of the same pinned rank. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K A : Type} [Field K] [Fintype A]
  {c p : ℝ} {x y : Format (Arena d) K}

theorem sideLog_pair (s : Bool) (x y : Format (Arena d) K) :
    sideLog s (x.pair y) ≤ sideLog s x + sideLog s y := by
  let := x.finite
  let := y.finite
  change Real.log (Cut.value (wall d s) (tensor x.data y.data)) ≤ _
  by_cases hz : tensor x.data y.data = 0
  · rw [hz,Cut.zero_value,Nat.cast_zero,Real.log_zero]
    exact add_nonneg (Cut.log_nonneg (wall d s) x.data) (Cut.log_nonneg (wall d s) y.data)
  exact (Cut.log_product (wall d s) x.data y.data hz).le

theorem toll_pair (x y : Format (Arena d) K) : toll (x.pair y) ≤ toll x + toll y := by
  have k := mul_le_mul_of_nonneg_left (sideLog_pair true x y)
    (sub_nonneg.mpr (reach_lt_one d).le)
  unfold toll
  linarith [sideLog_pair false x y]

theorem Stock.toll_le (h : Stock d K c x p) (hc : 0 < c) :
    toll x ≤ Real.log 2 * (c * Real.log p) := by
  induction h with
  | empty =>
    have eq (s : Bool) : sideLog s (oneBox (Arena d) K) = 0 := by
      change Real.log (Cut.value (wall d s) (fun _ : Arena d → Unit => (1 : K))) = 0
      rw [Cut.unit_value,Nat.cast_one,Real.log_one]
    simp [toll,eq]
  | @push u v r t s h ih =>
    rw [Real.log_mul h.pos.ne' s.pos.ne']
    exact (toll_pair u v).trans ((add_le_add ih (h.toll_le hc)).trans_eq (by ring))

theorem Locally.observed (s : Bool) {f : Tensor (Arena d) A K}
    (m : Locally x (box f)) (a : A) :
    Real.log (Cut.value (ports d) (observe a f)) ≤ sideLog s x := by
  let := x.finite
  change Restricts x.data f at m
  have le := (observe_le s a f).trans (Cut.monotone (wall d s) m)
  rcases Nat.eq_zero_or_pos (Cut.value (ports d) (observe a f)) with eq | pos
  · rw [eq,Nat.cast_zero,Real.log_zero]
    exact Cut.log_nonneg (wall d s) x.data
  exact Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast le)

theorem Single.observed_log {f : Tensor (Arena d) A K} (h : Single c (box f) p)
    (hc : 0 < c) (a : A) :
    (2-reach d) * Real.log (Cut.value (ports d) (observe a f)) ≤
      Real.log 2 * (c * Real.log p) := by
  obtain ⟨z,s,m⟩ := h
  apply le_trans _ (s.toll_le hc)
  have right := mul_le_mul_of_nonneg_left (m.observed true a)
    (sub_nonneg.mpr (reach_lt_one d).le)
  unfold toll
  linarith [m.observed false a]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
