import DeltaCircuitAlgebraicComplexity.ValiantCrossUniformFloor

/-! Preserve both side lengths under arbitrary restrictions and combine opposite asymmetric bounds. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [Fintype I] [DecidableEq I] {u v h : ℕ}

namespace Scheme

/-- If either of the two opposite strips has a kernel of dimension
six, the two weighted estimates can be summed. When the companion
kernel is shorter, use the uncompressed bound in that orientation. -/
theorem wide_loss (X : Scheme K I Q R S) (i : I)
    (loss : (X.D i).rank + 6 ≤ Fintype.card Q) :
    106 * Fintype.card I + 45 * Fintype.card Q ≤
      75 * (Fintype.card R + Fintype.card S) + 278 := by
  have h := X.loss_six i loss
  by_cases k : (X.A i).rank + 6 ≤ Fintype.card Q
  · have f := X.dual.swap.loss_six i (by simpa only [dual,swap,rank_transpose] using k)
    simp only [dual,swap,rank_transpose] at f
    have corner := X.corner i
    omega
  · have f := X.swap.reverse_six (by omega)
    omega

theorem floor_of_no_wide_loss
    (low : 75 * (Fintype.card R + Fintype.card S) + 278 <
      106 * Fintype.card I + 45 * Fintype.card Q) :
    UniformFloor I Q R S (Fintype.card Q - 5) := by
  intro E inst X i
  by_contra! short
  exact (not_le_of_gt low) (X.wide_loss i (by omega))

/-- Keep both side lengths. For a narrow rectangle the reverse bound
can be stronger than either alternative by itself. -/
theorem rectangular_cases (X : Scheme K I Q R S)
    (hi : 0 < Fintype.card I) (hq : 6 ≤ Fintype.card Q) :
    106 * Fintype.card I ≤ 75 * (Fintype.card R + Fintype.card S) ∧
    (106 * Fintype.card I + 45 * Fintype.card Q ≤
      75 * (Fintype.card R + Fintype.card S) + 278 ∨
    Fintype.card I + 2 * Fintype.card Q ≤ Fintype.card R + Fintype.card S + 12) := by
  constructor
  · have h := X.reverse_six hq
    have g := X.swap.reverse_six hq
    omega
  by_cases h : 106 * Fintype.card I + 45 * Fintype.card Q ≤
      75 * (Fintype.card R + Fintype.card S) + 278
  · exact Or.inl h
  have l := X.cost_of_floor (h := Fintype.card Q - 5) hi (by omega) (by omega)
    (floor_of_no_wide_loss (by omega)) (floor_of_no_wide_loss (by omega))
  right
  omega

end Scheme

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
