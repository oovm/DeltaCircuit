import DeltaCircuitAlgebraicComplexity.ValiantCrossRectangularCases

/-! Charge the larger companion rank before applying both long-side bounds to the same residual. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [Fintype I] [DecidableEq I] {u v h : ℕ}

namespace Scheme

/-- Choose the smaller of the two strip ranks for the input map.
The retained width then costs at least its own size and at least
the complementary width in the original budget. -/
theorem priced_residual (X : Scheme K I Q R S) (i : I)
    (hi : 2 ≤ Fintype.card I) (loss : (X.D i).rank + 6 ≤ Fintype.card Q)
    (order : (X.D i).rank ≤ (X.A i).rank) :
    181 * Fintype.card I + 150 * Fintype.card Q ≤
      150 * (Fintype.card R + Fintype.card S) + 1081 ∨
    106 * Fintype.card I + 60 * Fintype.card Q ≤
      75 * (Fintype.card R + Fintype.card S) + 384 := by
  obtain ⟨n,u,hn,hu,⟨Y⟩⟩ := X.restrict_at i
  have len : Fintype.card {j : I // j ≠ i} = Fintype.card I - 1 := by
    rw [Fintype.card_subtype_compl (fun j : I => j = i),Fintype.card_subtype_eq]
  have h := Y.rectangular_cases (by rw [len]; omega) (by rw [Fintype.card_fin]; omega)
  simp only [len,Fintype.card_fin] at h
  have corner := X.corner i
  rcases h with ⟨h,g|g⟩
  · right; omega
  · left; omega

theorem residual_choice (X : Scheme K I Q R S) (i : I)
    (hi : 2 ≤ Fintype.card I) (loss : (X.D i).rank + 6 ≤ Fintype.card Q) :
    181 * Fintype.card I + 150 * Fintype.card Q ≤
      150 * (Fintype.card R + Fintype.card S) + 1081 ∨
    106 * Fintype.card I + 60 * Fintype.card Q ≤
      75 * (Fintype.card R + Fintype.card S) + 384 := by
  rcases le_total (X.D i).rank (X.A i).rank with le|le
  · exact X.priced_residual i hi loss le
  · have h := X.dual.swap.priced_residual i hi
      (by simp only [dual,swap,rank_transpose]; omega)
      (by simp only [dual,swap,rank_transpose]; exact le)
    simpa only [add_comm (Fintype.card S) (Fintype.card R)] using h

theorem residual_floor (hi : 2 ≤ Fintype.card I)
    (h : 150 * (Fintype.card R + Fintype.card S) + 1081 <
      181 * Fintype.card I + 150 * Fintype.card Q)
    (g : 75 * (Fintype.card R + Fintype.card S) + 384 <
      106 * Fintype.card I + 60 * Fintype.card Q) :
    UniformFloor I Q R S (Fintype.card Q - 5) := by
  intro E inst X i
  by_contra! short
  rcases X.residual_choice i hi (by omega) with l|l <;> omega

theorem two_level (X : Scheme K I Q R S)
    (hi : 2 ≤ Fintype.card I) (hq : 6 ≤ Fintype.card Q) :
    (181 * Fintype.card I + 150 * Fintype.card Q ≤
      150 * (Fintype.card R + Fintype.card S) + 1081) ∨
    (106 * Fintype.card I + 60 * Fintype.card Q ≤
      75 * (Fintype.card R + Fintype.card S) + 384) ∨
    Fintype.card I + 2 * Fintype.card Q ≤ Fintype.card R + Fintype.card S + 12 := by
  by_contra! h
  have l := X.cost_of_floor (h := Fintype.card Q - 5) (by omega) (by omega) (by omega)
    (residual_floor hi (by omega) (by omega)) (residual_floor hi (by omega) (by omega))
  omega

end Scheme

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
