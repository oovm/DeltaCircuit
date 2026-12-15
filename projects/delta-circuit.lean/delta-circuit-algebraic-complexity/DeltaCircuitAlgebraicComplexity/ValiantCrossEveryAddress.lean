import DeltaCircuitAlgebraicComplexity.ValiantCrossArbitraryKernel

/-! A sufficiently small relative slack forces full rank at every original address. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [Fintype I] [DecidableEq I] {e : ℕ}

namespace Scheme

/-- A deficit of at least six in one strip forces an incompatible
bound on the other strip. No pivot assumption and no field extension. -/
theorem at_most_five (X : Scheme K I Q R S) (a : I)
    (size : Fintype.card Q ≤ Fintype.card I)
    (cap : Fintype.card R + Fintype.card S ≤ 2 * Fintype.card Q + e)
    (big : 75*e+106 < Fintype.card Q) :
    Fintype.card Q ≤ (X.D a).rank + 5 := by
  by_contra! loss
  have h := X.loss_six a (by omega)
  have k : (X.A a).rank + 6 ≤ Fintype.card Q := by omega
  have f := X.dual.swap.loss_six a (by simpa only [dual,swap,rank_transpose] using k)
  simp only [dual,swap,rank_transpose] at f
  have corner := X.corner a
  omega

theorem all_full (X : Scheme K I Q R S) (a : I)
    (size : Fintype.card Q ≤ Fintype.card I)
    (cap : Fintype.card R + Fintype.card S ≤ 2 * Fintype.card Q + e)
    (big : 75*e+106 < Fintype.card Q) :
    (X.D a).rank = Fintype.card Q := by
  have d := X.at_most_five a size cap big
  have l := X.dual.swap.at_most_five a size (e := e) (by omega) big
  simp only [dual,swap,rank_transpose] at l
  have bound := rank_le_card_height (X.D a)
  refine le_antisymm (rank_le_card_width _) ?_
  by_contra! miss
  rcases X.kernel_price a miss with h|h <;> omega

end Scheme

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
