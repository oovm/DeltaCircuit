import DeltaCircuitAlgebraicComplexity.ValiantTerminalLeg

/-! The two ends of each edge have opposite unit terminals. Collect
their lengths before taking any upper bound on the signed gain. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement
open Mixed

def routeLength (d : ℕ) (z : ℕ → ℕ → ℤ) (u : ℝ) : ℝ :=
  ∑ e ∈ Finset.range d, (leg d (z e) e (-1) u + leg d (z (e+1)) e 1 u)

theorem route_le (s : Profile ℕ) {d n : ℕ} (fits : 4^n ≤ d+1) (u : ℝ) :
    routeLength d (site s n) u ≤
      2*d - u * (gain d (site s n) : ℝ) + d*u^2*((d:ℝ)+1)^2 := by
  let z := site s n
  let delta (e : ℕ) := (z (e+1) e : ℝ) - (z e e : ℝ)
  have energy_le (i : ℕ) := mul_le_mul_of_nonneg_left
    (site_energy s n i d fits) (sq_nonneg u)
  have pair (e : ℕ) (he : e ∈ Finset.range d) :
      leg d (z e) e (-1) u + leg d (z (e+1)) e 1 u ≤
        2 - u * delta e + u^2*((d:ℝ)+1)^2 := by
    have lt := Finset.mem_range.mp he
    have left := leg_le lt (z e) (σ := -1) (by norm_num) u
    have right := leg_le lt (z (e+1)) (σ := 1) (by norm_num) u
    unfold delta
    dsimp [z] at *
    linarith [energy_le e, energy_le (e+1)]
  have eq : (gain d z : ℝ) = ∑ e ∈ Finset.range d, delta e := by
    simp [gain, delta]
  refine (Finset.sum_le_sum pair).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, ← eq]
  change _ ≤ 2*d - u * (gain d z : ℝ) + d*u^2*((d:ℝ)+1)^2
  exact le_of_eq (by ring)

/-- A budget for a single tree. The factor two allows a width
normalization up to twice the adaptive projection bound. -/
def supply (d w : ℕ) (u : ℝ) (z : ℕ → ℕ → ℤ) (s : Profile ℕ) : ℝ :=
  w * routeLength d z u + 2 * u * charge d z s

theorem supply_le {s : Profile ℕ} {d n : ℕ} (ord : s.slots.Perm (List.range (d+1)))
    (fits : 4^n ≤ d+1) (w : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    supply d w u (site s n) s ≤
      w * (2*d - u * (n * ((d:ℝ)+1) / 4) + d*u^2*((d:ℝ)+1)^2) +
      2 * u * (16 * s.longest * ((d:ℝ)+1)) := by
  have len : s.leaves = d+1 := by rw [← Profile.length_slots, ord.length_eq, List.length_range]
  have inc : (n:ℝ) * (d+1) ≤ 4 * (gain d (site s n) : ℝ) := by
    exact_mod_cast site_gain ord n fits
  have cost := charge_le d n s (ord.nodup_iff.mpr List.nodup_range)
  rw [len, Nat.cast_add, Nat.cast_one] at cost
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg w)
    refine (route_le s fits u).trans ?_
    exact add_le_add_left (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (by linarith : (n:ℝ) * (d+1) / 4 ≤
        (gain d (site s n) : ℝ)) hu) _) _
  · exact mul_le_mul_of_nonneg_left cost (by positivity)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement
