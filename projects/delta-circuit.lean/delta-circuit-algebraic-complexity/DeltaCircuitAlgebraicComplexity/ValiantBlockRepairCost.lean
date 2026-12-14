import DeltaCircuitAlgebraicComplexity.ValiantBlockReconstruction

/-! Charge all copies of the same subtree. No arithmetic sharing is used
in the truncated correction. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.BlockRead
open MvPolynomial Finset SparseOperators

variable {I A K : Type} [DecidableEq I] [DecidableEq A] [Fintype A] [Field K]

private theorem step_bound (s q m k : ℕ) :
    (s+2)*((q+1)*(m+1))^(k+1) + (q+1)*((s+2)*((q+1)*(m+1))^k) ≤
      (s+2)*((q+1)*(m+1+1))^(k+1) := by
  have le := Nat.pow_le_pow_left (Nat.mul_le_mul_left (q+1) (Nat.le_succ (m+1))) k
  calc
    _ = (s+2)*(((q+1)*(m+1))^k * ((q+1)*(m+1+1))) := by rw [pow_succ]; ring
    _ ≤ _ := by
      rw [pow_succ]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le)

theorem trim_tree {p : Poly I A K} {s : ℕ} (h : Formula p s) (l : List I) (k : ℕ) :
    ∃ d, Tree (trim fixBlock l k p) d ∧
      d+2 ≤ (s+2)*((Fintype.card A+1)*(l.length+1))^k := by
  induction l generalizing k with
  | nil =>
    obtain ⟨d,tr,c⟩ := h
    exact ⟨d,tr,(Nat.add_le_add_right c 2).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by simp)))⟩
  | cons i l ih =>
    cases k with
    | zero =>
      obtain ⟨d,tr,c⟩ := h
      exact ⟨d,tr,by simpa using c⟩
    | succ k =>
      obtain ⟨a,ta,ha⟩ := ih (k+1)
      obtain ⟨b,tb,hb⟩ := ih k
      obtain ⟨d,td,hd⟩ := fix_cost (show Formula _ b from ⟨b,tb,le_rfl⟩) i
      refine ⟨_,ta.add (td.sub tb),?_⟩
      rw [List.length_cons]
      apply le_trans _ (step_bound s (Fintype.card A) l.length k)
      apply le_trans _ (Nat.add_le_add ha (Nat.mul_le_mul_left (Fintype.card A+1) hb))
      rw [Nat.add_mul,one_mul]
      omega

theorem restore_formula [Fintype I] [Nonempty A] {p q : Poly I A K} {k s : ℕ}
    (h : Formula p s)
    (cap : p.totalDegree ≤ Fintype.card I + k) (zeros : ∀ i, erase i p = 0)
    (qc : q.totalDegree ≤ Fintype.card I) (qz : ∀ i, erase i q = 0)
    (same : ∀ z, eval (unit z) p = eval (unit z) q) :
    Formula q ((s+2)*((Fintype.card A+1)*(Fintype.card I+1))^k) := by
  obtain ⟨d,tr,c⟩ := trim_tree h (univ : Finset I).toList k
  rw [restore cap zeros qc qz same] at tr
  rw [length_toList,card_univ] at c
  exact ⟨d,tr,by omega⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.BlockRead
