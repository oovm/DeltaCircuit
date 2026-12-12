import DeltaCircuitAlgebraicComplexity.ValiantGridUncovered

/-! A matrix sampled in rectangles from a common flattening pays
one copy of its rank per pair of row and column labels. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Matrix

variable {K Q U V R C : Type} [Field K] [Fintype Q] [Fintype V]
  [Fintype R] [Fintype C]

theorem sum_matrix_rank {J : Type} (s : Finset J) (g : J → Matrix Q Q K) (r : ℕ)
    (le : ∀ j, (g j).rank ≤ r) : (∑ j ∈ s, g j).rank ≤ s.card * r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.card_insert_of_notMem hj,add_comm s.card,add_mul,one_mul]
    exact (rank_plus _ _).trans (Nat.add_le_add (le j) ih)

theorem rank_tiles (M : Matrix Q Q K) (W : Matrix U V K)
    (a : Q → R) (b : Q → C) (l : Q → C → U) (r : R → Q → V)
    (eq : ∀ i j, M i j = W (l i (b j)) (r (a i) j)) :
    M.rank ≤ Fintype.card R * Fintype.card C * W.rank := by
  classical
  let P (u : R) : Matrix Q Q K := Matrix.diagonal fun i => if a i = u then 1 else 0
  let D (v : C) : Matrix Q Q K := Matrix.diagonal fun j => if b j = v then 1 else 0
  let g (p : R × C) := P p.1 * W.submatrix (fun i => l i p.2) (r p.1) * D p.2
  have le (p : R × C) : (g p).rank ≤ W.rank :=
    (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (rank_submatrix_le _ _ _))
  have decomp : M = ∑ p, g p := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single (a i,b j)]
    · simp [g,P,D,diagonal_mul,mul_diagonal,eq]
    · rintro ⟨u,v⟩ _ ne
      by_cases au : a i = u
      · have bv : b j ≠ v := fun h => ne (Prod.ext au.symm h.symm)
        simp [g,D,mul_diagonal,bv]
      · simp [g,P,mul_diagonal,D,diagonal_mul,au]
    · simp
  rw [decomp,← Fintype.card_prod,← Finset.card_univ]
  exact sum_matrix_rank _ _ _ le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
