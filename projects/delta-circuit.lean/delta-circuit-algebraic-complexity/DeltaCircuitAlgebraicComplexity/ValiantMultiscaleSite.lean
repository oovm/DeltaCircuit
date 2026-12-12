import DeltaCircuitAlgebraicComplexity.ValiantAxisGain

/-! At scale 4^r the displacement has weight 4^r. Distinct scales
may use the same axis. Gain adds exactly, and the sum of coordinates
at any slot bounds its Euclidean length. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement
open Mixed

def site (t : Profile ℕ) : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | n+1, i, e => site t n i e + (4:ℤ)^n * axis (t.bucket (4^n) 0) i e

theorem site_nonneg (t : Profile ℕ) (n i e : ℕ) : 0 ≤ site t n i e := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [site]
    exact add_nonneg ih (mul_nonneg (by positivity) (by unfold axis; split <;> decide))

theorem axis_mass (c : ℕ → ℕ) (i d : ℕ) :
    ∑ e ∈ Finset.range d, axis c i e ≤ 1 := by
  by_cases h : first c i = 0
  · simp [axis, h]
  · have eq (e : ℕ) : first c i = e+1 ↔ first c i - 1 = e := by omega
    simp_rw [axis, eq]
    rw [Finset.sum_ite_eq]
    split <;> decide

theorem site_mass (t : Profile ℕ) (n i d : ℕ) :
    3 * (∑ e ∈ Finset.range d, site t n i e) + 1 ≤ (4:ℤ)^n := by
  induction n with
  | zero => simp [site]
  | succ n ih =>
    simp only [site, Finset.sum_add_distrib, ← Finset.mul_sum, pow_succ]
    have h := mul_le_mul_of_nonneg_left (axis_mass (t.bucket (4^n) 0) i d)
      (show 0 ≤ (4:ℤ)^n by positivity)
    rw [mul_one] at h
    omega

theorem gain_step (t : Profile ℕ) (n d : ℕ) :
    gain d (site t (n+1)) = gain d (site t n) +
      (4:ℤ)^n * gain d (axis (t.bucket (4^n) 0)) := by
  unfold gain
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [site]
  ring

theorem site_gain {t : Profile ℕ} {d : ℕ} (ord : t.slots.Perm (List.range (d+1)))
    (n : ℕ) (fits : 4^n ≤ d+1) :
    (n:ℤ) * (d+1) ≤ 4 * gain d (site t n) := by
  induction n with
  | zero => simp [gain, site]
  | succ n ih =>
    rw [pow_succ'] at fits
    have step := scale_gain ord (by positivity : 0 < 4^n) fits
    push_cast at step
    have prev := ih (by omega)
    rw [gain_step, Nat.cast_succ, add_mul, one_mul, mul_add (4:ℤ), ← mul_assoc (4:ℤ)]
    exact add_le_add prev step

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement
