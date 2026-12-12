import DeltaCircuitAlgebraicComplexity.LinearResponse
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Morgenstern's lower bound for the unnormalized discrete Fourier transform.
The model charges one operation for a new wire a·u + b·v, with both complex
coefficients of modulus at most one. Previously computed wires may be reused. -/

namespace DeltaCircuit.AlgebraicComplexity.LinearVolume

open Matrix

variable {N s : Nat} [NeZero N]

noncomputable def fourier (N : Nat) [NeZero N] (x : ZMod N → ℂ) : ZMod N → ℂ :=
  ZMod.dft x

theorem fourier_entry (i j : ZMod N) :
    responseMatrix (fourier N) i j = ZMod.stdAddChar (-(j*i)) := by
  change ZMod.dft (Pi.single j (1 : ℂ)) i - ZMod.dft (0 : ZMod N → ℂ) i = _
  rw [map_zero, Pi.zero_apply, sub_zero, ZMod.dft_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ h
    simp [Pi.single_apply, h]
  · simp

theorem fourier_mulVec (x : ZMod N → ℂ) :
    (responseMatrix (fourier N)) *ᵥ x = ZMod.dft x := by
  funext i
  simp only [Matrix.mulVec, dotProduct, fourier_entry, ZMod.dft_apply, smul_eq_mul]

/-- Fourier inversion identifies the square with a scaled reversal.
No assumption on the algorithm computing the transform is involved. -/
theorem fourier_square (N : Nat) [NeZero N] :
    responseMatrix (fourier N) * responseMatrix (fourier N) =
      (N : ℂ) • (1 : Matrix (ZMod N) (ZMod N) ℂ).submatrix (Equiv.neg _) id := by
  apply Matrix.mulVec_injective
  funext x
  rw [← mulVec_mulVec, fourier_mulVec, fourier_mulVec, ZMod.dft_dft, smul_mulVec]
  funext i
  change (N : ℂ) • x (-i) = (N : ℂ) • ((1 : Matrix (ZMod N) (ZMod N) ℂ) *ᵥ x) (-i)
  rw [one_mulVec]

theorem fourier_volume_sq (N : Nat) [NeZero N] :
    ‖(responseMatrix (fourier N)).det‖ ^ 2 = (N : ℝ) ^ N := by
  have h := congrArg (fun M => ‖Matrix.det M‖) (fourier_square N)
  rw [det_mul, det_smul, norm_mul, norm_mul, permuted_identity, mul_one,
    norm_pow, Complex.norm_natCast, ZMod.card] at h
  rwa [sq]

theorem fourier_size_power (h : Computes (fourier N) s) :
    (N : ℝ) ^ N ≤ (2 : ℝ) ^ (2*s) := by
  rw [← fourier_volume_sq N, Nat.mul_comm 2 s, pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) h.volume _

/-- Morgenstern's gate-count lower bound, valid at every positive length. -/
theorem morgenstern_fft (h : Computes (fourier N) s) :
    (N : ℝ) * Real.logb 2 N / 2 ≤ s := by
  have pos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have bound := Real.log_le_log (pow_pos pos N) (fourier_size_power h)
  rw [Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at bound
  rw [Real.logb, ← mul_div_assoc, div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
    div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  rwa [mul_comm (s : ℝ) 2]

end DeltaCircuit.AlgebraicComplexity.LinearVolume
