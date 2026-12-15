import DeltaCircuitAlgebraicComplexity.ValiantSweepWideRank

/-! The minimum over all wide-cut sums pays for addition and for every two-site implementation. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Matrix
open scoped Classical

open Finset Live

variable {K Q J : Type} [Field K] {d m p w t : ℕ}

variable {n : ℕ} {f : Ports (Fin w) d → K}

/-- Use one common unit for the aggregate and all the incompatible
cuts. A candidate with rank at most w^j has rate at most j. -/
def widePrice (fit : n^2 ≤ d) (f : Ports (Fin w) d → K) : ℝ :=
  travel d n + (4*n / Real.log w) * Real.log (wideRank fit f)

theorem widePrice_add (fit : n^2 ≤ d) (hw : 1 < w) :
    Terminal.BinaryBound (widePrice (K := K) (w := w) fit)
      (4*n / Real.log w * Real.log 2) := by
  intro x y hx hy nz
  have hw' : 0 < Real.log w := Real.log_pos (by exact_mod_cast hw)
  have L : 0 ≤ 4*(n:ℝ) / Real.log w := by positivity
  have step (z : Ports (Fin w) d → K) (hz : z ≠ 0)
      (h : wideRank fit (x+y) ≤ 2 * wideRank fit z) :
      widePrice fit (x+y) ≤ widePrice fit z + 4*n / Real.log w * Real.log 2 := by
    have a := Real.log_le_log (by exact_mod_cast wideRank_pos fit nz :
      0 < (wideRank fit (x+y) : ℝ)) (by exact_mod_cast h :
        (wideRank fit (x+y) : ℝ) ≤ 2 * (wideRank fit z : ℝ))
    have b : 0 < (wideRank fit z : ℝ) := by exact_mod_cast wideRank_pos fit hz
    rw [Real.log_mul (by norm_num) b.ne'] at a
    unfold widePrice
    linarith only [mul_le_mul_of_nonneg_left a L]
  have cap := wideRank_add fit x y
  rcases le_total (wideRank fit x) (wideRank fit y) with h|h
  · exact (step y hy (by omega)).trans (add_le_add_left (le_max_right _ _) _)
  · exact (step x hx (by omega)).trans (add_le_add_left (le_max_left _ _) _)

theorem widePrice_transport (fit : n^2 ≤ d) (hw : 1 < w) (c : Side) (r j : ℕ)
    (nz : f ≠ 0) (wide : n^2 ≤ (boundary c d).card)
    (rep : Separated (cutTable c f) r) (low : r ≤ w^j) :
    widePrice fit f ≤ travel d n + 4*(n:ℝ)*j := by
  have h := ((WideSum.part wide rep).cap fit).trans low
  have x : 0 < Real.log w := Real.log_pos (by exact_mod_cast hw)
  have le := Real.log_le_log (by exact_mod_cast wideRank_pos fit nz :
    0 < (wideRank fit f : ℝ)) (by exact_mod_cast h :
      (wideRank fit f : ℝ) ≤ (w:ℝ)^j)
  rw [Real.log_pow] at le
  apply add_le_add_right
  refine (mul_le_mul_of_nonneg_left le (show 0 ≤ 4*(n:ℝ) / Real.log w by positivity)).trans_eq ?_
  field_simp

/-- The only numerical comparison still required, besides choosing
the alphabet large enough, is the aggregate price of the equalities. -/
def widePriceCertificate (fit : n^2 ≤ d) (hw : 1 < w)
    (room : 4*n / Real.log w * Real.log 2 * d ≤ 1)
    (floor : 8*(d:ℝ)^2 ≤ widePrice fit (equalityTable K d w)) :
    TwoSitePrice K d n w where
  price := widePrice fit
  premium := 4*n / Real.log w * Real.log 2
  nonneg := by
    have x : 0 < Real.log w := Real.log_pos (by exact_mod_cast hw)
    positivity
  loss := room
  binary := widePrice_add fit hw
  equalities := floor
  transport c _ r j := widePrice_transport fit hw c r j

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
