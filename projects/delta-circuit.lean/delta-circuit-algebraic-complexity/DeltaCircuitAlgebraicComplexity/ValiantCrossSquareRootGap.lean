import DeltaCircuitAlgebraicComplexity.ValiantCrossRectangleLimit

/-! A square root additive gap for unrestricted pairs of opposite flattenings over any field. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype I] [DecidableEq I] {q e : ℕ}

/-- Use at least half the available addresses for the middle letter.
The outer alphabets need only exceed twice the square root of the width. -/
theorem rectangle_alphabet (pos : 0 < e) (big : (322*e+2)^2 < q) :
    ∃ n l : ℕ, 3*e+16 ≤ q ∧ 3 ≤ n ∧ 2*n+l < q ∧
      160*(n*e)+27*e < q ∧ 2*q^2 < n^2*l := by
  let d := 161*e
  let n := (q-1) / d
  let l := (q+1) / 2
  have dp : 161 ≤ d := by unfold d; omega
  have qpos : 0 < q := by omega
  have low : n*d ≤ q-1 := Nat.div_mul_le_self _ _
  have top : q ≤ (n+1)*d := by
    have h := Nat.lt_mul_div_succ (q-1) (show 0 < d by omega)
    rw [Nat.mul_comm] at h
    unfold n
    omega
  have strong : 4*(d+1)^2 < q := by
    rw [show 4*(d+1)^2 = (322*e+2)^2 by unfold d; ring]
    exact big
  have thick : (d+1)*d < q := by nlinarith
  have dn : d ≤ n := by
    by_contra! h
    have b := Nat.mul_le_mul_right d (show n+1 ≤ d+1 by omega)
    omega
  have cover : q ≤ n*(d+1) := by rw [Nat.succ_mul] at top; rw [Nat.mul_succ]; omega
  have side : 4*q < n^2 := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le ((d+1)^2))
    calc
      4*q*(d+1)^2 = q*(4*(d+1)^2) := by ring
      _ < q*q := Nat.mul_lt_mul_of_pos_left strong qpos
      _ = q^2 := by ring
      _ ≤ (n*(d+1))^2 := Nat.pow_le_pow_left cover 2
      _ = n^2*(d+1)^2 := mul_pow _ _ _
  have half : q ≤ 2*l := by unfold l; omega
  have h : 161*n ≤ n*d := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ dp
  refine ⟨n,l,?_,by omega,?_,?_,?_⟩
  · unfold d at dp dn
    omega
  · unfold l
    omega
  · have b := Nat.mul_le_mul_right e (show 27 ≤ n by omega)
    rw [show n*d = 161*(n*e) by unfold d; ring] at low
    omega
  · calc
      2*q^2 = 2*q*q := by ring
      _ ≤ 2*q*(2*l) := Nat.mul_le_mul_left _ half
      _ = 4*q*l := by ring
      _ < n^2*l := Nat.mul_lt_mul_of_pos_right side (by omega)

/-- Above the two-width term the additional rank grows at least
as the square root of the smaller dimension. -/
theorem Joint.rectangle_gap {F G : EndMat (I × Q) K} (h : Joint F G)
    (size : Fintype.card Q ≤ Fintype.card I) (many : 16 ≤ Fintype.card Q)
    (big : (322*e+2)^2 < Fintype.card Q) :
    2 * Fintype.card Q + e < F.rank + G.rank := by
  by_cases z : e = 0
  · letI : Nonempty Q := Fintype.card_pos_iff.mp (by omega)
    subst e
    exact h.square_gap size (many.trans size)
  obtain ⟨n,l,length,probes,room,small,large⟩ := rectangle_alphabet (Nat.pos_of_ne_zero z) big
  by_contra! cap
  exact (not_le_of_gt large) (h.rectangle_limit size (length.trans size) cap probes
    (lt_of_lt_of_le room size) small)

theorem Joint.square_root_gap {F G : EndMat (I × Q) K} (h : Joint F G)
    (many : 16 ≤ min (Fintype.card I) (Fintype.card Q))
    (big : (322*e+2)^2 < min (Fintype.card I) (Fintype.card Q)) :
    2 * min (Fintype.card I) (Fintype.card Q) + e < F.rank + G.rank := by
  rcases le_total (Fintype.card Q) (Fintype.card I) with le|le
  · rw [min_eq_right le] at many big ⊢
    exact h.rectangle_gap le many big
  · rw [min_eq_left le] at many big ⊢
    have b := h.flip.rectangle_gap le many big
    have f := rank_submatrix_le F (Prod.swap : Q × I → I × Q) (Prod.swap : Q × I → I × Q)
    have g := rank_submatrix_le Gᵀ (Prod.swap : Q × I → I × Q) (Prod.swap : Q × I → I × Q)
    rw [rank_transpose] at g
    exact lt_of_lt_of_le b (Nat.add_le_add f g)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
