import DeltaCircuitAlgebraicComplexity.ValiantChainIdentity
import Mathlib.LinearAlgebra.Matrix.Rank

/-! A common alternating flattening for sums of unrelated split trees.
The intermediate index keeps the group occurrence and its joint label. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain
open Mixed Matrix

variable {K Q : Type} [Field K]

private theorem separate (a b : Q) (d : ℕ) (l : List ℕ)
    (f : ℕ → Q × Q → K) :
    ∃ u v : Word Q d → K, ∀ x y,
      (l.map fun i => f i (alternate a d b x y i)).prod = u x * v y := by
  let z : Word Q d := fun _ => a
  induction l with
  | nil => exact ⟨fun _ => 1, fun _ => 1, fun _ _ => by simp⟩
  | cons i l ih =>
    obtain ⟨u, v, eq⟩ := ih
    rcases one_side a d i with left | right
    · refine ⟨fun x => f i (alternate a d b x z i) * u x, v, fun x y => ?_⟩
      rw [List.map_cons, List.prod_cons, eq, left b x y z, mul_assoc]
    · refine ⟨u, fun y => f i (alternate a d b z y i) * v y, fun x y => ?_⟩
      rw [List.map_cons, List.prod_cons, eq, right b b x y z, mul_left_comm]

def mass (gs : List (Group ℕ Q K)) : ℕ :=
  (gs.map fun g => Fintype.card g.tree.Labels).sum

theorem joint_factorization (a b : Q) (d : ℕ) (gs : List (Group ℕ Q K)) :
    ∃ (A : Type) (_ : Fintype A) (u v : A → Word Q d → K),
      Fintype.card A = mass gs ∧ ∀ x y,
        (gs.map (fun g => g.table (List.range (d+1)) (alternate a d b x y))).sum =
          ∑ i, u i x * v i y := by
  induction gs with
  | nil =>
    exact ⟨Empty, inferInstance, fun e => e.elim, fun e => e.elim, by simp [mass], by simp⟩
  | cons g gs ih =>
    obtain ⟨A, inst, u, v, size, eq⟩ := ih
    have single (r : g.tree.Labels) := separate a b d (List.range (d+1))
      (fun i z => Profile.factor i g.tree g.rules r (i,z))
    choose l t split using single
    refine ⟨g.tree.Labels ⊕ A, inferInstance, Sum.elim l u, Sum.elim t v, ?_, ?_⟩
    · rw [Fintype.card_sum, size]
      simp [mass]
    · intro x y
      rw [List.map_cons, List.sum_cons, eq, Fintype.sum_sum_type]
      exact congrArg (· + ∑ i, u i x * v i y) (Finset.sum_congr rfl (fun r _ => split r x y))

theorem mass_lower [Fintype Q] (a b : Q) (d : ℕ) (gs : List (Group ℕ Q K))
    (eq : ∀ e, target K (List.range (d+1)) a b e =
      (gs.map fun g => g.table (List.range (d+1)) e).sum) :
    Fintype.card Q ^ d ≤ mass gs := by
  classical
  obtain ⟨A, inst, u, v, size, fact⟩ := joint_factorization a b d gs
  let L : Matrix (Word Q d) A K := Matrix.of fun x i => u i x
  let R : Matrix A (Word Q d) K := Matrix.of v
  have id : L * R = 1 := by
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact (fact x y).symm.trans ((eq _).symm.trans (identity_table K a b d x y))
  have le := (rank_mul_le_left L R).trans (rank_le_card_width L)
  rw [id, rank_one, size] at le
  simpa [Word, Fintype.card_fun] using le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain
