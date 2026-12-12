import DeltaCircuitAlgebraicComplexity.ValiantTerminalTag
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Only two formats are needed to pay for ordinary addition: the
original terminals and the same terminals with one extra tag bit.
The score of the zero table is never passed to a logarithm in a bound. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Terminal

structure Scores (d : ℕ) (Q K : Type) [Fintype Q] [Field K] where
  value : Table d Q K → ℝ
  marked : Table d (Bool × Q) K → ℝ
  positive : ∀ f, f ≠ 0 → 0 < value f
  monotone : ∀ x y, LocalImage x y → value y ≤ marked x
  direct : ∀ f g, marked (tagged f g) = value f + value g

namespace Scores
variable {d : ℕ} {Q K : Type} [Fintype Q] [Field K] (S : Scores d Q K)

def price (scale : ℝ) (f : Table d Q K) := scale * Real.log (S.value f)

theorem subadd (f g : Table d Q K) :
    S.value (f+g) ≤ S.value f + S.value g :=
  (S.monotone _ _ (add_local f g)).trans_eq (S.direct f g)

theorem binary {scale : ℝ} (hs : 0 ≤ scale) :
    BinaryBound (S.price scale) (scale * Real.log 2) := by
  intro f g hf hg nz
  have pos := S.positive _ nz
  have factor (x : Table d Q K) (hx : x ≠ 0)
      (le : S.value (f+g) ≤ 2 * S.value x) :
      S.price scale (f+g) ≤ S.price scale x + scale * Real.log 2 := by
    have bound := Real.log_le_log pos le
    rw [Real.log_mul (by norm_num) (S.positive x hx).ne'] at bound
    unfold price
    rw [← mul_add, add_comm (Real.log (S.value x))]
    exact mul_le_mul_of_nonneg_left bound hs
  rcases le_total (S.value f) (S.value g) with le | le
  · exact (factor g hg (by linarith [S.subadd f g])).trans
      (add_le_add_left (le_max_right _ _) _)
  · exact (factor f hf (by linarith [S.subadd f g])).trans
      (add_le_add_left (le_max_left _ _) _)

theorem nonzero_witness {A : Type} (f : A → Table d Q K) (xs : List A)
    {r : ℕ} (count : xs.length ≤ 2^r) (nz : (xs.map f).sum ≠ 0)
    {scale : ℝ} (hs : 0 ≤ scale) :
    ∃ x ∈ xs, f x ≠ 0 ∧
      S.price scale (xs.map f).sum ≤ S.price scale (f x) + scale * Real.log 2 * r :=
  (S.binary hs).witness (mul_nonneg hs (Real.log_nonneg (by norm_num))) f r xs count nz

end Scores
end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Terminal
