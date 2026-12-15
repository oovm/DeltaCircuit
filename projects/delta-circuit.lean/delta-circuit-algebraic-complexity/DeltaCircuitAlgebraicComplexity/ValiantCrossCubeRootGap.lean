import DeltaCircuitAlgebraicComplexity.ValiantCrossTripleLimit

/-! An unbounded additive improvement over twice the smaller side, with an explicit integer threshold. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype I] [DecidableEq I] {q e : ℕ}

/-- Choose the alphabet before taking the dimension bound. Rounding
down costs at most one unit in the denominator. -/
theorem triple_alphabet (pos : 0 < e) (big : (34*e+2)^3 < q) :
    ∃ n : ℕ, 3*e+16 ≤ q ∧ 3*n < q ∧ 17*(n*e) < q ∧ 8*q^2 < n^3 := by
  let d := 17*e
  let n := (q-1) / d
  have dp : 17 ≤ d := by unfold d; omega
  have qpos : 0 < q := by omega
  have low : n*d ≤ q-1 := Nat.div_mul_le_self _ _
  have top : q ≤ (n+1)*d := by
    have h := Nat.lt_mul_div_succ (q-1) (show 0 < d by omega)
    rw [Nat.mul_comm] at h
    unfold n
    omega
  have thick : (d+1)*d < q := by
    refine lt_of_le_of_lt ?_ big
    change (d+1)*d ≤ (34*e+2)^3
    have k : 34*e+2 = 2*(d+1) := by unfold d; omega
    rw [k]
    nlinarith [Nat.zero_le (d^3)]
  have dn : d ≤ n := by
    by_contra! h
    have l := Nat.mul_le_mul_right d (show n+1 ≤ d+1 by omega)
    omega
  have cover : q ≤ n*(d+1) := by rw [Nat.succ_mul] at top; rw [Nat.mul_succ]; omega
  have strong : 8*(d+1)^3 < q := by
    rw [show 8*(d+1)^3 = (34*e+2)^3 by unfold d; ring]
    exact big
  have t : 8*q^2 < n^3 := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le ((d+1)^3))
    calc
      8*q^2*(d+1)^3 = q^2*(8*(d+1)^3) := by ring
      _ < q^2*q := Nat.mul_lt_mul_of_pos_left strong (by positivity)
      _ = q^3 := by ring
      _ ≤ (n*(d+1))^3 := Nat.pow_le_pow_left cover 3
      _ = n^3*(d+1)^3 := mul_pow _ _ _
  have h : 17*n ≤ n*d := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ dp
  refine ⟨n,?_,by omega,?_,t⟩
  · unfold d at dp dn
    omega
  · rw [show 17*(n*e) = n*d by unfold d; ring]
    omega

/-- The excess above twice the smaller side is unbounded. -/
theorem Joint.additive_gap {F G : EndMat (I × Q) K} (h : Joint F G)
    (size : Fintype.card Q ≤ Fintype.card I) (many : 16 ≤ Fintype.card Q)
    (big : (34*e+2)^3 < Fintype.card Q) :
    2 * Fintype.card Q + e < F.rank + G.rank := by
  by_cases z : e = 0
  · letI : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
    simpa [z] using h.square_gap size (many.trans size)
  obtain ⟨n,length,room,small,large⟩ := triple_alphabet (Nat.pos_of_ne_zero z) big
  by_contra! cap
  exact (not_le_of_gt large) (h.triple_limit size (length.trans size) cap
    (lt_of_lt_of_le room size) small)

theorem Joint.cube_root_gap {F G : EndMat (I × Q) K} (h : Joint F G)
    (many : 16 ≤ min (Fintype.card I) (Fintype.card Q))
    (big : (34*e+2)^3 < min (Fintype.card I) (Fintype.card Q)) :
    2 * min (Fintype.card I) (Fintype.card Q) + e < F.rank + G.rank := by
  rcases le_total (Fintype.card Q) (Fintype.card I) with le|le
  · rw [min_eq_right le] at many big ⊢
    exact h.additive_gap le many big
  · rw [min_eq_left le] at many big ⊢
    have b := h.flip.additive_gap le many big
    have f := rank_submatrix_le F (Prod.swap : Q × I → I × Q) (Prod.swap : Q × I → I × Q)
    have g := rank_submatrix_le Gᵀ (Prod.swap : Q × I → I × Q) (Prod.swap : Q × I → I × Q)
    rw [rank_transpose] at g
    exact lt_of_lt_of_le b (Nat.add_le_add f g)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
