import DeltaCircuitAlgebraicComplexity.ValiantGaussianDirections
import DeltaCircuitAlgebraicComplexity.ValiantRouteBudget
import Mathlib.Analysis.Real.Pi.Bounds

/-! Compare the Gaussian support-function normalization with the finite
budget, separately at every subtree of a common placement. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement.Directions
open MeasureTheory ProbabilityTheory Mixed

def width (d : ℕ) (z : ℕ → ℕ → ℤ) (t : Profile ℕ) :=
  Real.sqrt (2 * Real.pi) * ∫ x, peak d z t x ∂stdGaussian (Space d)

theorem span_nonneg (d : ℕ) (z : ℕ → ℕ → ℤ) (t : Profile ℕ) (x : Space d) :
    0 ≤ (gaussian d).spanAt d z t x := by
  obtain ⟨i, hi⟩ := slot_nonempty t
  have h := add_le_add (Finset.le_sup' (fun j => (gaussian d).project d (z j) x) hi)
    (Finset.le_sup' (fun j => -(gaussian d).project d (z j) x) hi)
  rw [add_neg_cancel] at h
  exact h

theorem width_le {s t : Profile ℕ} (d n : ℕ) (h : Profile.Below t s)
    (nd : s.slots.Nodup) : width d (site s n) t ≤ 2 * extent d (site s n) t := by
  have bound := (gaussian d).span_le_extent (fun i => (axisMap d i).continuous.measurable)
    d n h nd
  have pos : 0 ≤ ∫ x, (gaussian d).spanAt d (site s n) t x ∂stdGaussian (Space d) :=
    integral_nonneg (fun x => span_nonneg _ _ _ x)
  rw [span_twice] at bound pos
  have c : Real.sqrt (2 * Real.pi) ≤ 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  unfold width
  exact (mul_le_mul_of_nonneg_right c (by linarith :
    0 ≤ ∫ x, peak d (site s n) t x ∂stdGaussian (Space d))).trans (by linarith)

def broadcast (d : ℕ) (z : ℕ → ℕ → ℤ) : Profile ℕ → ℝ
  | .tip _ => 0
  | .node j l r => j * width d z (.node j l r) + broadcast d z l + broadcast d z r

private theorem below_trans {a b c : Profile ℕ} (ab : Profile.Below a b)
    (bc : Profile.Below b c) : Profile.Below a c := by
  induction bc with
  | here => exact ab
  | left j r _ ih => exact .left j r ih
  | right j l _ ih => exact .right j l ih

theorem broadcast_le {s t : Profile ℕ} (d n : ℕ) (h : Profile.Below t s)
    (nd : s.slots.Nodup) :
    broadcast d (site s n) t ≤ 2 * charge d (site s n) t := by
  induction t with
  | tip => simp [broadcast, charge]
  | node j l r il ir =>
    have top := mul_le_mul_of_nonneg_left (width_le d n h nd) (Nat.cast_nonneg (α := ℝ) j)
    have left := il (below_trans (.left j r .here) h)
    have right := ir (below_trans (.right j l .here) h)
    rw [broadcast, charge]
    exact (add_le_add (add_le_add top left) right).trans_eq (by ring)

theorem cost_le_supply (s : Profile ℕ) (d n w : ℕ) (nd : s.slots.Nodup)
    {u : ℝ} (hu : 0 ≤ u) :
    w * routeLength d (site s n) u + u * broadcast d (site s n) s ≤
      supply d w u (site s n) s := by
  unfold supply
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    (broadcast_le d n .here nd) hu).trans_eq (by ring))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement.Directions
