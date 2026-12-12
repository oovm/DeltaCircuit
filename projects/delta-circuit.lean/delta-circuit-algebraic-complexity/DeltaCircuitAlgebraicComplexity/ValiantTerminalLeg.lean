import DeltaCircuitAlgebraicComplexity.ValiantAddressCharge
import Mathlib.Analysis.Real.Sqrt

/-! Distances from a displaced slot to the two signed terminals of an
edge. The linear term retains its sign; the remainder is quadratic. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement
open Mixed

def energy (d : ℕ) (z : ℕ → ℤ) : ℝ :=
  ∑ i ∈ Finset.range d, (z i : ℝ)^2

def leg (d : ℕ) (z : ℕ → ℤ) (e : ℕ) (σ u : ℝ) : ℝ :=
  Real.sqrt (∑ i ∈ Finset.range d, ((if e = i then σ else 0) - u * (z i : ℝ))^2)

theorem leg_sq {d e : ℕ} (he : e < d) (z : ℕ → ℤ) {σ : ℝ} (hs : σ^2 = 1) (u : ℝ) :
    (leg d z e σ u)^2 = 1 - 2*σ*u*(z e : ℝ) + u^2 * energy d z := by
  have step (i : ℕ) :
      ((if e = i then σ else 0) - u * (z i : ℝ))^2 =
        (if e = i then 1 - 2*σ*u*(z i : ℝ) else 0) + u^2*(z i : ℝ)^2 := by
    split
    · nlinarith
    · ring
  unfold leg energy
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  simp_rw [step]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr he),
    Finset.mul_sum]

theorem leg_le {d e : ℕ} (he : e < d) (z : ℕ → ℤ) {σ : ℝ} (hs : σ^2 = 1) (u : ℝ) :
    leg d z e σ u ≤ 1 - σ*u*(z e : ℝ) + u^2 * energy d z / 2 := by
  nlinarith [leg_sq he z hs u, sq_nonneg (leg d z e σ u - 1)]

theorem site_energy (t : Profile ℕ) (n i d : ℕ) (fits : 4^n ≤ d+1) :
    energy d (site t n i) ≤ ((d:ℝ)+1)^2 := by
  let x (e : ℕ) : ℝ := site t n i e
  have pos (e : ℕ) : 0 ≤ x e := by unfold x; exact_mod_cast site_nonneg t n i e
  have cap : ∑ e ∈ Finset.range d, x e ≤ (d:ℝ)+1 := by
    have h := site_mass t n i d
    have le : (∑ e ∈ Finset.range d, site t n i e) ≤ (d:ℤ)+1 := by
      have h' : (4:ℤ)^n ≤ (d:ℤ)+1 := by exact_mod_cast fits
      omega
    unfold x
    exact_mod_cast le
  calc
    _ ≤ ∑ e ∈ Finset.range d, x e * ((d:ℝ)+1) := by
      refine Finset.sum_le_sum (fun e he => ?_)
      rw [sq]
      exact mul_le_mul_of_nonneg_left ((Finset.single_le_sum (f := x) (fun j _ =>
        pos j) he).trans cap) (pos e)
    _ ≤ ((d:ℝ)+1)^2 := by
      rw [← Finset.sum_mul, sq]
      exact mul_le_mul_of_nonneg_right cap (by positivity)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement
