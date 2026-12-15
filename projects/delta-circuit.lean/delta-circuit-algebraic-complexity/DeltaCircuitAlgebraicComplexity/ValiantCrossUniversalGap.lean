import DeltaCircuitAlgebraicComplexity.ValiantCrossSquareGap

/-! A strict two-width lower bound for two opposite flattenings over every field. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype I] [DecidableEq I]

theorem cubic_threshold (m : ℕ) (many : 15 ≤ m) : 2 * (m+1)^3 < 2^m := by
  induction m, many using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have step : (m + 1 + 1)^3 ≤ 2 * (m+1)^3 := by
      nlinarith [Nat.mul_le_mul_right (m^2) hm,Nat.mul_le_mul_right m hm]
    rw [pow_succ 2 m]
    omega

/-- No assumptions on either rank separately, on pivot ranks, or
on the characteristic. Directions in opposite groups may cancel freely. -/
theorem Joint.square_gap [Nonempty Q] {F G : EndMat (I × Q) K} (h : Joint F G)
    (size : Fintype.card Q ≤ Fintype.card I) (many : 16 ≤ Fintype.card I) :
    2 * Fintype.card Q < F.rank + G.rank := by
  obtain ⟨X⟩ := h.scheme
  let m := Fintype.card I - 1
  have le : 15 ≤ m := by unfold m; omega
  have e : m + 1 = Fintype.card I := by unfold m; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (m+1)) ≤ Fintype.card I by rw [Fintype.card_fin,e])
  have room : Fintype.card Q ≤ m+1 := size.trans e.ge
  have big := lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left room 3))
    (cubic_threshold m le)
  have res := ((X.select f).extend (algebraMap K (AlgebraicClosure K))).square_gap room le big
  simpa only [Fintype.card_fin] using res

theorem Joint.beyond_twice {F G : EndMat (I × Q) K} (h : Joint F G)
    (many : 16 ≤ min (Fintype.card I) (Fintype.card Q)) :
    2 * min (Fintype.card I) (Fintype.card Q) < F.rank + G.rank := by
  have hi : 16 ≤ Fintype.card I := many.trans (min_le_left _ _)
  have hq : 16 ≤ Fintype.card Q := many.trans (min_le_right _ _)
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  letI : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
  rcases le_total (Fintype.card Q) (Fintype.card I) with le|le
  · rw [min_eq_right le]
    exact h.square_gap le hi
  · rw [min_eq_left le]
    have b := h.flip.square_gap le hq
    have f := rank_submatrix_le F (Prod.swap : Q × I → I × Q) (Prod.swap : Q × I → I × Q)
    have g := rank_submatrix_le Gᵀ (Prod.swap : Q × I → I × Q) (Prod.swap : Q × I → I × Q)
    rw [rank_transpose] at g
    exact lt_of_lt_of_le b (Nat.add_le_add f g)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
