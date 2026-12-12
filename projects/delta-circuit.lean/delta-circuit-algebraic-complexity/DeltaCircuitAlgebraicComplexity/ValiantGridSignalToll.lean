import DeltaCircuitAlgebraicComplexity.ValiantGridLegBounds

/-! A weighted sum of the two log ranks bounds each individual stock
term. Ordinary addition will be handled only after pinning its output. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal Placement Placement.Directions
variable {d : ℕ} {K : Type} [Field K] {c p : ℝ} {x : Format (Arena d) K}

def sideLog (s : Bool) (x : Format (Arena d) K) : ℝ :=
  letI := x.finite
  Real.log (Cut.value (wall d s) x.data)

def toll (x : Format (Arena d) K) : ℝ :=
  sideLog false x + (1-reach d) * sideLog true x

theorem signal_log_le (s : Bool) (K : Type) [Field K] (g : Grid d) (S : Site d → Prop) :
    sideLog s (signal K g S) ≤ Real.log 2 := by
  let w := share false (Idle.image (place g) S)
  have h := Cut.word_le (wall d s) K w
  rw [Fintype.card_bool] at h
  change Real.log (Cut.value (wall d s) (array K w)) ≤ _
  rcases Nat.eq_zero_or_pos (Cut.value (wall d s) (array K w)) with e | pos
  · rw [e, Nat.cast_zero,Real.log_zero]
    exact Real.log_nonneg (by norm_num)
  exact Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast h)

theorem absent_log (s : Bool) (K : Type) [Field K] (g : Grid d) (S : Site d → Prop)
    (h : ∀ i, ¬S (.inr (i,s))) : sideLog s (signal K g S) = 0 := by
  have no : ¬Cut.crosses (wall d s) (Idle.image (place g) S) := by
    rintro ⟨⟨i,hi⟩,_⟩
    exact h i hi
  have eq := Cut.local_free (wall d s) K 1 zero_le_one false no
  simp only [Cut.cost,one_mul] at eq
  exact eq

theorem demand_toll (K : Type) [Field K] (e : Fin d) :
    toll (demand K e) ≤ Real.log 2 * 2 := by
  have b (s : Bool) : sideLog s (demand K e) ≤ Real.log 2 :=
    signal_log_le s K (0 : Grid d) _
  have h := mul_le_mul_of_nonneg_left (b true) (sub_nonneg.mpr (reach_lt_one d).le)
  have log := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  unfold toll
  linarith [b false,mul_nonneg (reach_nonneg d) log]

theorem internal_toll (K : Type) [Field K] (g : Grid d) (s : Profile ℕ) :
    toll (signal K g (members d s)) = 0 := by
  have h (b : Bool) := absent_log b K g (members d s) (fun _ => id)
  rw [toll,h,h,mul_zero,add_zero]

theorem leg_toll (K : Type) [Field K] (g : Grid d) (p : Port d) :
    toll (signal K g (fun i : Site d => i = .inl (endpoint p) ∨ i = .inr p)) ≤
      Real.log 2 * lengthAt d (read g) (stepSize d) p := by
  have log := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  rcases p with ⟨e,b⟩
  cases b
  · unfold toll
    rw [absent_log true K g _ (by simp),mul_zero,add_zero]
    exact (signal_log_le _ _ _ _).trans
      ((mul_one _).ge.trans (mul_le_mul_of_nonneg_left (negative_leg g e) log))
  · unfold toll
    rw [absent_log false K g _ (by simp),zero_add,mul_comm]
    exact mul_le_mul (signal_log_le _ _ _ _) (positive_leg g e)
      (sub_nonneg.mpr (reach_lt_one d).le) log

theorem Supply.toll_le (h : Supply d K c x p) (hc : 0 < c) :
    toll x ≤ Real.log 2 * (c * Real.log p) := by
  cases h with
  | target e =>
    rw [Real.log_exp,mul_div_cancel₀ _ hc.ne']
    exact demand_toll K e
  | diagonal g s _ =>
    rw [Real.log_exp,mul_div_cancel₀ _ hc.ne',internal_toll]
    exact mul_nonneg (Real.log_nonneg (by norm_num)) (diagonal_nonneg g s)
  | link g p =>
    rw [Real.log_exp,mul_div_cancel₀ _ hc.ne']
    exact leg_toll K g p

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
