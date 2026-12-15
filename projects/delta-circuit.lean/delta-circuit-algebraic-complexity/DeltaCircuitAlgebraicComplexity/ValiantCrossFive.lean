import DeltaCircuitAlgebraicComplexity.ValiantCrossCompress

/-! Five addresses exclude the optimum attained on every single triple. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K R S Q : Type} [Field K] [Infinite K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] {m : ℕ}

namespace Scheme

omit [Infinite K] in
theorem corner {I : Type} (X : Scheme K I Q R S) (i : I) :
    Fintype.card Q ≤ (X.A i).rank + (X.D i).rank := by
  have h := rank_plus (X.A i * X.B i) (X.C i * X.D i)
  rw [X.diag,rank_one] at h
  exact h.trans (Nat.add_le_add (rank_mul_le_left _ _) (rank_mul_le_right _ _))

omit [Infinite K] in
theorem base (X : Scheme K (Fin 1) Q R S) :
    Fintype.card Q ≤ Fintype.card R + Fintype.card S :=
  (X.corner 0).trans (Nat.add_le_add (rank_le_card_width _) (rank_le_card_height _))

theorem descend (X : Scheme K (Fin (m+1)) Q R S) :
    ∃ n u d : ℕ, n + d = Fintype.card Q ∧ u + n ≤ Fintype.card R ∧
      d ≤ Fintype.card S ∧ Nonempty (Scheme K (Fin m) (Fin n) (Fin u) (Fin d)) := by
  obtain ⟨Y,h⟩ := X.choose_pivot
  obtain ⟨n,u,hn,hu,ok⟩ := Y.compress h
  have c := Y.corner 0
  exact ⟨n,u,_,hn,by omega,rank_le_card_height _,ok⟩

theorem two (X : Scheme K (Fin 2) Q R S) :
    2 * Fintype.card Q ≤ Fintype.card R + 3 * Fintype.card S := by
  obtain ⟨n,u,d,hn,hu,hd,⟨Y⟩⟩ := X.descend
  have low := Y.base
  simp only [Fintype.card_fin] at low
  omega

theorem three (X : Scheme K (Fin 3) Q R S) :
    3 * Fintype.card Q ≤ Fintype.card R + 6 * Fintype.card S := by
  obtain ⟨n,u,d,hn,hu,hd,⟨Y⟩⟩ := X.descend
  have low := Y.two
  simp only [Fintype.card_fin] at low
  omega

theorem four (X : Scheme K (Fin 4) Q R S) :
    14 * Fintype.card Q ≤ 11 * Fintype.card R + 10 * Fintype.card S := by
  obtain ⟨Y,h⟩ := X.choose_pivot
  obtain ⟨n,u,hn,hu,⟨Z⟩⟩ := Y.compress h
  have low := Z.swap.three
  simp only [Fintype.card_fin] at low
  have sk := Y.skew (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have c := Y.corner 0
  omega

theorem five_weighted (X : Scheme K (Fin 5) Q R S) :
    189 * Fintype.card Q ≤ 135 * Fintype.card R + 148 * Fintype.card S := by
  obtain ⟨Y,h⟩ := X.choose_pivot
  obtain ⟨n,u,hn,hu,⟨Z⟩⟩ := Y.compress h
  have low := Z.four
  simp only [Fintype.card_fin] at low
  have sk := Y.skew (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have cap := Y.pivot_bound (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  omega

theorem five (X : Scheme K (Fin 5) Q R S) :
    378 * Fintype.card Q ≤ 283 * (Fintype.card R + Fintype.card S) := by
  have a := X.five_weighted
  have b := X.swap.five_weighted
  omega

end Scheme

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
