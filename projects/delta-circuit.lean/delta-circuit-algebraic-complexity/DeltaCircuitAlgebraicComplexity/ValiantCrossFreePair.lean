import DeltaCircuitAlgebraicComplexity.ValiantCrossOneAction

/-! Charge a weighted pair by the last alphabet alone, with no bound on the first alphabet. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S Z J : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [DecidableEq I] [Fintype Z] [Fintype J]

namespace Residue

/-- The left letter may range freely. Only the right letter needs
a short list of labels, even for the error at the first position. -/
theorem free_front (X : Residue K I Q R S) (w : Z → K) (b : Z → I)
    (c : J → I) (k : Z → J) (t : I) :
    (∑ z, w z • (X.err (b z) t * X.N (c (k z)))).rank ≤ Fintype.card J * X.slack := by
  have l := bundle_right w k (fun z => X.P (b z)) (fun j => X.T t * X.N (c j))
  have r := bundle w k (fun _ => X.U t) (fun z => X.V (b z) * X.N (c (k z)))
  simp only [err,Matrix.add_mul,Matrix.mul_assoc,smul_add,Finset.sum_add_distrib,slack,Nat.mul_add]
  exact (rank_plus _ _).trans (Nat.add_le_add l r)

def action (w : Z → K) (L : I → EndMat Q K) (b c : Z → I) :=
  ∑ z, w z • (L (b z) * L (c z))

/-- The same weighted pair is tested both on and off the chosen address. -/
theorem free_pair (X : Residue K I Q R S) (w : Z → K) (b : Z → I)
    (c : J → I) (k : Z → J) (t : I) (away : ∀ z, b z ≠ t) :
    ∃ E : EndMat Q K, E.rank ≤ 2 * (Fintype.card J * X.slack) ∧
      (∑ z, keep w (c ∘ k) t z • X.L (b z)) =
        action w X.L b (c ∘ k) * X.Y t - X.Y t * action w X.N b (c ∘ k) + E := by
  let E (z : Z) := X.err (b z) t * X.N (c (k z)) + X.L (b z) * X.err (c (k z)) t
  refine ⟨∑ z, w z • E z,?_,?_⟩
  · simp only [E,smul_add,Finset.sum_add_distrib,two_mul]
    exact (rank_plus _ _).trans (Nat.add_le_add (X.free_front w b c k t)
      (X.back w c k (fun z => X.L (b z)) t))
  · simp only [action,Function.comp_apply,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,
      Matrix.mul_smul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,← smul_sub,← smul_add]
    refine Finset.sum_congr rfl fun z _ => ?_
    have aux : keep w (c ∘ k) t z • X.L (b z) =
        w z • (hit K Q (b z) t * X.N (c (k z)) + X.L (b z) * hit K Q (c (k z)) t) := by
      by_cases h : c (k z) = t <;> simp [keep,hit,h,away z]
    rw [aux,X.atom,X.atom]
    congr 1
    simp only [E,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
    abel

theorem hidden_pair (X : Residue K I Q R S) (w : Z → K) (b : Z → I)
    (c : J → I) (k : Z → J) (t : I) (away : ∀ z, b z ≠ t) (miss : ∀ j, c j ≠ t)
    (low : (action w X.N b (c ∘ k)).rank ≤ 3 * (Fintype.card J * X.slack)) :
    (action w X.L b (c ∘ k) * X.Y t).rank ≤ 5 * (Fintype.card J * X.slack) := by
  obtain ⟨E,he,h⟩ := X.free_pair w b c k t away
  have z : ∑ d, keep w (c ∘ k) t d • X.L (b d) = 0 := by simp [keep,miss]
  rw [z] at h
  rw [sub_eq_iff_eq_add.mp (eq_neg_of_add_eq_zero_left h.symm)]
  exact (rank_plus _ _).trans ((Nat.add_le_add ((minus_rank _).trans he)
    ((rank_mul_le_right _ _).trans low)).trans (by omega))

theorem active_pair (X : Residue K I Q R S) (w : Z → K) (b : Z → I)
    (c : J → I) (k : Z → J) (t : I) (away : ∀ z, b z ≠ t)
    (low : (action w X.N b (c ∘ k)).rank ≤ 3 * (Fintype.card J * X.slack)) :
    (∑ z, keep w (c ∘ k) t z • X.L (b z)).rank ≤
      (action w X.L b (c ∘ k)).rank + 5 * (Fintype.card J * X.slack) := by
  obtain ⟨E,he,h⟩ := X.free_pair w b c k t away
  rw [h,sub_eq_add_neg]
  exact (rank_plus _ _).trans ((Nat.add_le_add ((rank_plus _ _).trans
    (Nat.add_le_add (rank_mul_le_left _ _) ((minus_rank _).trans
      ((rank_mul_le_right _ _).trans low)))) he).trans (by omega))

end Residue

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
