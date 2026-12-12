import DeltaCircuitAlgebraicComplexity.ValiantCutCost

/-! Extending a terminal partition by arbitrary internal sites only
adds zero rows and columns to a padded terminal tensor. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut
open Matrix Terminal

variable {X Y L R A K : Type} [Field K] {d : ℕ}
    (s : X ⊕ Y ≃ Fin (d+1)) (e : L ⊕ R ≃ Port d)

def extend : (X ⊕ L) ⊕ (Y ⊕ R) ≃ Site d :=
  (Equiv.sumSumSumComm X L Y R).trans (Equiv.sumCongr s e)

theorem join_slots (x : X ⊕ L → A) (y : Y ⊕ R → A) (i : Fin (d+1)) :
    join (extend s e) x y (.inl i) =
      join s (fun k => x (.inl k)) (fun k => y (.inl k)) i := by
  obtain ⟨k, rfl⟩ := s.surjective i
  cases k <;> simp [join, extend, Equiv.sumSumSumComm]

theorem join_ports (x : X ⊕ L → A) (y : Y ⊕ R → A) (p : Port d) :
    join (extend s e) x y (.inr p) =
      join e (fun k => x (.inr k)) (fun k => y (.inr k)) p := by
  obtain ⟨k, rfl⟩ := e.surjective p
  cases k <;> simp [join, extend, Equiv.sumSumSumComm]

open scoped Classical in
theorem pad_entry (a : A) (f : Table d A K) (x : X ⊕ L → A) (y : Y ⊕ R → A) :
    flat (extend s e) (pad a f) x y =
      if (∀ i, x (.inl i) = a) ∧ (∀ i, y (.inl i) = a) then
        flat e f (fun k => x (.inr k)) (fun k => y (.inr k)) else 0 := by
  have h : (∀ i, join (extend s e) x y (.inl i) = a) ↔
      (∀ i, x (.inl i) = a) ∧ (∀ i, y (.inl i) = a) := by
    simp_rw [join_slots]
    rw [← s.forall_congr_right]
    simp [join, Sum.forall]
  simp only [flat, Matrix.of_apply, pad, h, join_ports]

variable [Fintype X] [Fintype Y] [Fintype L] [Fintype R] [Fintype A]
    [DecidableEq X] [DecidableEq Y] [DecidableEq L] [DecidableEq R]

theorem padded_value (a : A) (f : Table d A K) :
    value (extend s e) (pad a f) = value e f := by
  classical
  let M := flat (extend s e) (pad a f)
  let N := flat e f
  let u (x : X ⊕ L → A) := fun i => x (.inr i)
  let v (y : Y ⊕ R → A) := fun i => y (.inr i)
  let l (x : X ⊕ L → A) : K := if ∀ i, x (.inl i) = a then 1 else 0
  let r (y : Y ⊕ R → A) : K := if ∀ i, y (.inl i) = a then 1 else 0
  have big : M = Matrix.diagonal l * (N.submatrix u v) * Matrix.diagonal r := by
    ext x y
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hx : ∀ i, x (.inl i) = a <;> by_cases hy : ∀ i, y (.inl i) = a <;>
      simp [M, N, pad_entry, l, r, hx, hy, u, v]
  have small : N = M.submatrix (fun x => Sum.elim (fun _ => a) x)
      (fun y => Sum.elim (fun _ => a) y) := by
    ext x y
    simp [M, N, pad_entry]
  change M.rank = N.rank
  apply le_antisymm
  · rw [big]
    exact (rank_mul_le_left _ _).trans
      ((rank_mul_le_right _ _).trans (rank_submatrix_le _ _ _))
  · rw [small]
    exact rank_submatrix_le _ _ _

theorem common [Nonempty L] [Nonempty R] (a : A) (f : Table d A K)
    (α : ℝ) (hα : 0 ≤ α) :
    (cost (extend s e) K α hα).val (pad a f) =
      α * Real.log ((weights e K).val f) := by
  simp only [cost, weights, padded_value]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut
