import DeltaCircuitAlgebraicComplexity.ValiantSweepFixedSummand
import DeltaCircuitAlgebraicComplexity.ValiantGridRobustSeparation

/-! A finite two-center displacement with an explicit gap against an arbitrary rank exponent. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Matrix
open scoped Classical

open Finset Live

variable {K Q J : Type} [Field K] {d m p w t : ℕ}

/-- Start with two opposite terminals at radius 4d for each edge.
Move the two sides to opposite centers, with coordinate 2 on n²
chosen crossing edges. The communication distance is 4n. -/
def travel (d n : ℕ) : ℝ :=
  2*(n:ℝ)^2 * Real.sqrt ((4*(d:ℝ))^2 + 4*(n:ℝ)^2 - 16*d) +
  2*((d:ℝ)-(n:ℝ)^2) * Real.sqrt ((4*(d:ℝ))^2 + 4*(n:ℝ)^2)

private theorem tangent_sqrt (a b : ℝ) (pos : 0 ≤ b) :
    2*a*Real.sqrt b ≤ a^2 + b := by
  nlinarith only [sq_nonneg (a - Real.sqrt b),Real.sq_sqrt pos]

/-- One finite displacement is sufficient. No convexity or derivative
of a price function is assumed in this numerical estimate. -/
theorem travel_saving {n : ℕ} (hd : 0 < d) (fit : n^2 ≤ d) :
    travel d n + 3*(n:ℝ)^2 ≤ 8*(d:ℝ)^2 := by
  have one : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hn : (n:ℝ)^2 ≤ d := by exact_mod_cast fit
  have nn : 0 ≤ (4*(d:ℝ))^2 + 4*(n:ℝ)^2 - 16*d := by
    nlinarith [sq_nonneg (n:ℝ)]
  have a := tangent_sqrt (4*d) ((4*(d:ℝ))^2 + 4*(n:ℝ)^2 - 16*d) nn
  have b := tangent_sqrt (4*d) ((4*(d:ℝ))^2 + 4*(n:ℝ)^2) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 4*(d:ℝ) by positivity)
  unfold travel
  linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hn)]

def spanSize (p : ℕ) := 2*(p+1)

theorem travel_gap (fit : (spanSize p)^2 ≤ d) :
    travel d (spanSize p) + 4*(spanSize p:ℝ)*p + 1 < 8*(d:ℝ)^2 := by
  have pos : 0 < spanSize p := by unfold spanSize; omega
  have h := travel_saving ((pow_pos pos 2).trans_le fit) fit
  have gain : 4*(spanSize p:ℝ)*p + 1 < 3*(spanSize p:ℝ)^2 := by
    unfold spanSize
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) p]
  linarith only [gain,h]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
