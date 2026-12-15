import DeltaCircuitAlgebraicComplexity.ValiantMixedTransfer

/-! Pass one projection through three mismatched addresses of the same four-terminal table. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K Q I R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S]

theorem erase_image (X : Matrix Q S K) :
    ∃ P : EndMat Q K, P * X = 0 ∧ Fintype.card Q ≤ P.rank + X.rank := by
  obtain ⟨U,V,L,_,e,inv,_⟩ := split_rank X
  have kill : (1-U*L)*X = 0 := by
    refine (congrArg (fun Y => (1-U*L)*Y) e.symm).trans ?_
    rw [← Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc U,inv,
      Matrix.mul_one,sub_self,Matrix.zero_mul]
  have h := rank_plus (1-U*L) (U*L)
  rw [sub_add_cancel,rank_one] at h
  have cap := (rank_mul_le_left U L).trans (rank_le_card_width U)
  rw [Fintype.card_fin] at cap
  exact ⟨_,kill,h.trans (Nat.add_le_add_left cap _)⟩

/-- A mismatch transfers a projected rank from one orientation to the
other. Only the unused dimension at this particular input is charged. -/
theorem cross_step (P : EndMat Q K) (A : Matrix Q R K) (B : Matrix R Q K)
    (C : Matrix Q S K) (D : Matrix S Q K) (zero : A*B + C*D = 0) :
    (P*A).rank + B.rank ≤ (P*C).rank + Fintype.card R := by
  have e : P*A*B = -(P*C*D) := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_neg,eq_neg_of_add_eq_zero_left zero]
  have low := rank_mul_ge (P*A) B
  rw [e] at low
  exact low.trans (Nat.add_le_add_right ((minus_rank _).trans (rank_mul_le_left _ _)) _)

theorem cross_walk (A : I → Matrix Q R K) (B : I → Matrix R Q K)
    (C : I → Matrix Q S K) (D : I → Matrix S Q K)
    {i j k : I} (diag : A i * B i + C i * D i = 1)
    (ij : A i * B j + C j * D i = 0)
    (kj : A k * B j + C j * D k = 0)
    (ki : A k * B i + C i * D k = 0) :
    Fintype.card Q + (B i).rank + (B j).rank + (D k).rank ≤
      (C i).rank + 2 * Fintype.card R + Fintype.card S := by
  obtain ⟨P,kill,keep⟩ := erase_image (C i)
  have fixed := congrArg (fun X => P * X) diag
  simp only [Matrix.mul_add,← Matrix.mul_assoc,kill,Matrix.zero_mul,add_zero,Matrix.mul_one] at fixed
  have lower := rank_mul_le_left (P*A i) (B i)
  rw [fixed] at lower
  have a := cross_step P _ _ _ _ ij
  have b := cross_step P _ _ _ _ ((add_comm _ _).trans kj)
  have c := cross_step P _ _ _ _ ki
  rw [kill,rank_zero] at c
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
