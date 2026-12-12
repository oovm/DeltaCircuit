import DeltaCircuitAlgebraicComplexity.ValiantNetworkRelay

/-! All slots can take one common integer step towards any pair on
distinct axes. The broadcast remains free and both legs shorten. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
open Mixed Terminal Placement Placement.Directions MeasureTheory ProbabilityTheory
variable {d w : ℕ} {K : Type} [Field K]

theorem width_translate (d : ℕ) (v : ℕ → ℤ) (s : Profile ℕ) :
    width d (fun _ => v) s = 0 := by
  have sp : (gaussian d).spanAt d (fun _ => v) s = fun _ => 0 := by
    funext x
    simp [spanAt]
  have h := span_twice d (fun _ => v) s
  rw [sp, integral_zero] at h
  unfold width
  rw [((mul_eq_zero.mp h.symm).resolve_left (by norm_num)), mul_zero]

theorem Calibration.translated {P : Cost (Site d) K} {v : ℕ → ℤ} {u : ℝ}
    (C : Calibration P w (fun _ => v) u) (p q : Port d) :
    P.distance (0 : Fin (2^w)) (.inr p) (.inr q) ≤
      w * lengthAt d (fun _ => v) u p + w * lengthAt d (fun _ => v) u q := by
  let a : Fin (2^w) := 0
  have free : P.val (array K (hub d a)) ≤ 0 := by
    have h := C.diagonal w (Loop.trunk d) (by simp [trunk_slots])
    simpa only [a, hub, width_translate, mul_zero] using h
  have mid := (P.via_hub a (endpoint p) (endpoint q)).trans free
  have l : P.distance a (.inr p) (.inl (endpoint p)) ≤
      w * lengthAt d (fun _ => v) u p := (P.symm a _ _).le.trans (C.link a p)
  refine (P.triangle a _ (.inl (endpoint p)) _).trans (add_le_add l ?_)
  refine (P.triangle a _ (.inl (endpoint q)) _).trans ?_
  exact (add_le_add mid (C.link a q)).trans_eq (zero_add _)

def polarity (b : Bool) : ℤ := if b then 1 else -1

theorem polarity_sq (b : Bool) : (polarity b : ℝ)^2 = 1 := by
  cases b <;> norm_num [polarity]

theorem signed_short (v : ℕ → ℤ) (unit : ∀ i, (v i : ℝ)^2 = 1) (p : Port d)
    (agree : v p.1.val = polarity p.2) :
    lengthAt d (fun _ => v) (stepSize d) p < 1 := by
  have en : energy d v = d := by simp [energy, unit]
  have l := leg_le p.1.isLt v (polarity_sq p.2) (stepSize d)
  rw [agree, en, show (polarity p.2 : ℝ) * stepSize d * polarity p.2 =
    stepSize d by rw [mul_right_comm, ← sq, polarity_sq, one_mul]] at l
  have small : 1 - stepSize d + stepSize d ^ 2 * d / 2 < 1 := by
    unfold stepSize
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have len : lengthAt d (fun _ => v) (stepSize d) p =
      leg d v p.1.val (polarity p.2) (stepSize d) := by
    rcases p with ⟨e,b⟩
    cases b <;> simp [lengthAt, polarity]
  rw [len]
  exact l.trans_lt small

theorem short_pair (p q : Port d) (hpq : p.1 ≠ q.1) :
    ∃ v : ℕ → ℤ, lengthAt d (fun _ => v) (stepSize d) p < 1 ∧
      lengthAt d (fun _ => v) (stepSize d) q < 1 := by
  let v (i : ℕ) := if i = p.1.val then polarity p.2 else polarity q.2
  have unit (i : ℕ) : (v i : ℝ)^2 = 1 := by unfold v; split <;> apply polarity_sq
  have ne : q.1.val ≠ p.1.val := fun h => hpq (Fin.ext h.symm)
  exact ⟨v, signed_short v unit p (by simp [v]), signed_short v unit q (by simp [v, ne])⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network
