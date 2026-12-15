import DeltaCircuitAlgebraicComplexity.ValiantCrossPricedResidual

/-! Keep the longer side in the unrestricted lower bound and separate the eleven-fifths threshold. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [Fintype I] [DecidableEq I] {u v h : ℕ}

theorem Joint.two_level {F G : EndMat (I × Q) K} (h : Joint F G)
    (hi : 2 ≤ Fintype.card I) (hq : 6 ≤ Fintype.card Q) :
    (181 * Fintype.card I + 150 * Fintype.card Q ≤
      150 * (F.rank + G.rank) + 1081) ∨
    (106 * Fintype.card I + 60 * Fintype.card Q ≤
      75 * (F.rank + G.rank) + 384) ∨
    Fintype.card I + 2 * Fintype.card Q ≤ F.rank + G.rank + 12 := by
  obtain ⟨X⟩ := h.scheme
  simpa only [Fintype.card_fin] using X.two_level hi hq

theorem Joint.long_side {F G : EndMat (I × Q) K} (h : Joint F G)
    (size : Fintype.card Q ≤ Fintype.card I) (six : 6 ≤ Fintype.card Q) :
    331 * Fintype.card Q + 150 * (Fintype.card I - Fintype.card Q) ≤
      150 * (F.rank + G.rank) + 1081 := by
  obtain ⟨X⟩ := h.scheme
  have w := (X.rectangular_cases (by omega) six).1
  simp only [Fintype.card_fin] at w
  rcases h.two_level (by omega) six with t|t|t <;> omega

/-- The longer side contributes in addition to the smaller-side rate. -/
theorem Joint.both_sides {F G : EndMat (I × Q) K} (h : Joint F G)
    (six : 6 ≤ min (Fintype.card I) (Fintype.card Q)) :
    181 * min (Fintype.card I) (Fintype.card Q) +
      150 * max (Fintype.card I) (Fintype.card Q) ≤ 150 * (F.rank + G.rank) + 1081 := by
  rcases le_total (Fintype.card Q) (Fintype.card I) with le|le
  · have t := h.long_side le (by omega)
    omega
  · have b := h.flip.long_side le (by omega)
    have f := rank_submatrix_le F (Prod.swap : Q × I → I × Q) (Prod.swap : Q × I → I × Q)
    have g := rank_submatrix_le Gᵀ (Prod.swap : Q × I → I × Q) (Prod.swap : Q × I → I × Q)
    rw [rank_transpose] at g
    omega

theorem Joint.eleven_fifths {F G : EndMat (I × Q) K} (h : Joint F G)
    (many : 1082 ≤ min (Fintype.card I) (Fintype.card Q)) :
    11 * min (Fintype.card I) (Fintype.card Q) < 5 * (F.rank + G.rank) := by
  have t := h.both_sides (by omega)
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
