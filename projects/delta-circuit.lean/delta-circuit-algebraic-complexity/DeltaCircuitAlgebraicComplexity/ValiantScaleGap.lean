import DeltaCircuitAlgebraicComplexity.ValiantProjectionGap

/-! Coarse scales translate a whole subtree. At finer scales, use a
power-of-four upper bound on leaf count to sum a geometric series. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement
open Mixed

theorem color_square {s t : Profile ℕ} (h : Profile.Below t s) (nd : s.slots.Nodup)
    {r n : ℕ} (big : t.leaves ≤ 4^r) (hn : n ≤ r) :
    ((t.colors (s.bucket (4^n) 0)).card : ℝ) ≤ (2 * (2:ℝ)^(r-n))^2 := by
  have cnt := h.few_colors nd (by positivity : 0 < 4^n) 0
  have div : t.leaves / 4^n ≤ 4^(r-n) := by
    have bound : t.leaves ≤ 4^(r-n)*4^n := by rw [← pow_add, Nat.sub_add_cancel hn]; exact big
    have : t.leaves / 4^n ≤ 4^(r-n)*4^n / 4^n := Nat.div_le_div_right bound
    rwa [Nat.mul_div_cancel _ (by positivity : 0 < 4^n)] at this
  have pos : 0 < (4:ℕ)^(r-n) := by positivity
  have le : (t.colors (s.bucket (4^n) 0)).card ≤ (2 * (2:ℕ)^(r-n))^2 := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm (r-n), pow_mul]
    norm_num
    omega
  exact_mod_cast le

namespace Frame
variable {Ω : Type} [Fintype Ω] (P : Frame Ω) {s t : Profile ℕ}

theorem coarse_zero (d : ℕ) (h : Profile.Below t s) (nd : s.slots.Nodup)
    (x y : Ω → ℕ) (hx : ∀ ω, x ω ∈ t.slots) (hy : ∀ ω, y ω ∈ t.slots)
    {n : ℕ} (small : t.leaves ≤ 4^n) :
    P.gap d (site s (n+1)) x y = P.gap d (site s n) x y := by
  obtain ⟨v, hv⟩ := h.small nd small 0
  have same (ω : Ω) : axis (s.bucket (4^n) 0) (x ω) = axis (s.bucket (4^n) 0) (y ω) :=
    axis_same ((hv _ (hx ω)).trans (hv _ (hy ω)).symm)
  rw [gap_step]
  simp only [gap, same, sub_self, mul_zero, add_zero]

theorem fine_gap (d : ℕ) (h : Profile.Below t s) (nd : s.slots.Nodup)
    (x y : Ω → ℕ) (hx : ∀ ω, x ω ∈ t.slots) (hy : ∀ ω, y ω ∈ t.slots)
    {r : ℕ} (big : t.leaves ≤ 4^r) (n : ℕ) (hn : n ≤ r) :
    P.gap d (site s n) x y ≤ 4 * (2:ℝ)^r * (2^n - 1) := by
  induction n with
  | zero => simp [gap, site, eval]
  | succ n ih =>
    have le : n ≤ r := by omega
    have step := P.selection_gap d (s.bucket (4^n) 0) t x y hx hy
      (by positivity) (color_square h nd big le)
    rw [gap_step]
    refine (add_le_add (ih le) (mul_le_mul_of_nonneg_left step (by positivity : (0:ℝ) ≤ 4^n))).trans ?_
    have e : (2:ℝ)^(r-n) * 2^n = 2^r := by rw [← pow_add, Nat.sub_add_cancel le]
    rw [show (4:ℝ)^n = (2^n)^2 by rw [← pow_mul, Nat.mul_comm n, pow_mul]; norm_num,
      ← e, pow_succ]
    exact le_of_eq (by ring)

end Frame
end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement
