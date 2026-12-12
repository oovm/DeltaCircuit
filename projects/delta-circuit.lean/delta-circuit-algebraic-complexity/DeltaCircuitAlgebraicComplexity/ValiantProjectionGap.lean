import DeltaCircuitAlgebraicComplexity.ValiantProjectionMoment

/-! The mean distance of any two selected projections is controlled
by the square root of the number of colors, without independence. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement.Frame
open Mixed

variable {Ω : Type} [Fintype Ω] (P : Frame Ω)

def mean (f : Ω → ℝ) : ℝ := ∑ ω, P.mass ω * f ω

theorem mean_sq (f : Ω → ℝ) : (P.mean f)^2 ≤ P.mean (fun ω => (f ω)^2) := by
  have e : 0 ≤ ∑ ω, P.mass ω * (f ω - P.mean f)^2 :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (P.positive ω) (sq_nonneg _)
  have step (ω : Ω) : P.mass ω * (f ω - P.mean f)^2 =
      P.mass ω * (f ω)^2 - P.mass ω * f ω * (2 * P.mean f) +
        P.mass ω * (P.mean f)^2 := by ring
  simp_rw [step] at e
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, P.normalized] at e
  unfold mean at *
  nlinarith

def gap (d : ℕ) (z : ℕ → ℕ → ℤ) (x y : Ω → ℕ) : ℝ :=
  P.mean (fun ω => P.eval d (z (x ω)) ω) -
  P.mean (fun ω => P.eval d (z (y ω)) ω)

theorem selection_gap (d : ℕ) (c : ℕ → ℕ) (t : Profile ℕ)
    (x y : Ω → ℕ) (hx : ∀ ω, x ω ∈ t.slots) (hy : ∀ ω, y ω ∈ t.slots)
    {M : ℝ} (pos : 0 ≤ M) (bound : ((t.colors c).card : ℝ) ≤ M^2) :
    P.gap d (axis c) x y ≤ 2*M := by
  have sq (p : Ω → ℕ) (hp : ∀ ω, p ω ∈ t.slots) :
      (P.mean (fun ω => P.eval d (axis c (p ω)) ω))^2 ≤ M^2 :=
    (P.mean_sq _).trans ((P.selection_second d c t p hp).trans bound)
  have l := sq x hx
  have r := sq y hy
  unfold gap
  have up := (sq_le_sq₀ (abs_nonneg _) pos).mp ((sq_abs _).le.trans l)
  have lo := (sq_le_sq₀ (abs_nonneg _) pos).mp ((sq_abs _).le.trans r)
  linarith [(abs_le.mp up).2, (abs_le.mp lo).1]

theorem gap_step (d : ℕ) (s : Profile ℕ) (n : ℕ) (x y : Ω → ℕ) :
    P.gap d (site s (n+1)) x y = P.gap d (site s n) x y +
      (4:ℝ)^n * P.gap d (axis (s.bucket (4^n) 0)) x y := by
  have step (p : Ω → ℕ) :
      P.mean (fun ω => P.eval d (site s (n+1) (p ω)) ω) =
      P.mean (fun ω => P.eval d (site s n (p ω)) ω) +
      (4:ℝ)^n * P.mean (fun ω => P.eval d (axis (s.bucket (4^n) 0) (p ω)) ω) := by
    unfold mean eval
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    dsimp only
    rw [mul_left_comm ((4:ℝ)^n), ← mul_add]
    apply congrArg (P.mass ω * ·)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    simp only [site, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  unfold gap
  rw [step, step]
  ring

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement.Frame
