import DeltaCircuitAlgebraicComplexity.ValiantCutBarrier
import Mathlib.Tactic.LinearCombination

/-! Two end-slot responses that vanish independently give an obstruction
to a sum, even when each of the two decoders has arbitrarily many bits. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Matching

variable {Q K : Type} [Nontrivial Q] [Field K]

/-- A two-coordinate linear combination annihilates an arbitrary vector,
with coefficient one on the coordinate we will keep. -/
theorem annihilator (u : Q → K) :
    ∃ i r : Q, ∃ s : K, i ≠ r ∧ u i = s * u r := by
  by_cases h : ∃ r, u r ≠ 0
  · obtain ⟨r, hr⟩ := h
    obtain ⟨i, hi⟩ := exists_ne r
    exact ⟨i, r, u i / u r, hi, (div_mul_cancel₀ _ hr).symm⟩
  · push Not at h
    obtain ⟨i, r, hi⟩ := exists_pair_ne Q
    exact ⟨i, r, 0, hi, by simp [h]⟩

/- The middle slot is kept fixed. Taking the two differences together
kills both summands, whereas one corner of the equality table survives. -/
open scoped Classical in
theorem two_ends (u v : Q → K) (g h : Q → Q → Q → K) :
    ¬ ∀ i j k l, (if j = i ∧ l = k then (1 : K) else 0) =
      u i * g j k l + h i j k * v l := by
  intro eq
  obtain ⟨i, r, s, ir, eu⟩ := annihilator u
  obtain ⟨l, z, t, lz, ev⟩ := annihilator v
  have a := eq i i l l
  have b := eq r i l l
  have c := eq i i l z
  have d := eq r i l z
  simp only [ir, lz.symm, and_self, true_and, false_and, ↓reduceIte, eu, ev] at a b c d
  apply one_ne_zero (α := K)
  linear_combination a - s * b - t * c + s * t * d

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Matching
