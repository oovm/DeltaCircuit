import DeltaCircuitAlgebraicComplexity.ValiantGridKernelProjection

/-! Shrink any admissible set of coordinate widths before choosing the
kernel. The new volume is at most twice the deficient rank, or one at zero. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {J : Type} [Fintype J]

theorem thin_box (u : J → ℕ) (m : ℕ) (room : m < ∏ i, u i) :
    ∃ w : J → ℕ, (∀ i, w i ≤ u i) ∧ m < (∏ i, w i) ∧ (∏ i, w i) ≤ max 1 (2*m) := by
  classical
  let P (n : ℕ) := ∃ w : J → ℕ, (∀ i, w i ≤ u i) ∧ m < n ∧ (∏ i, w i) = n
  have ex : ∃ n, P n := ⟨_,u,fun _ => le_rfl,room,rfl⟩
  obtain ⟨w,cap,lt,eq⟩ := Nat.find_spec ex
  refine ⟨w,cap,eq.symm ▸ lt,?_⟩
  by_cases tiny : ∀ i, w i ≤ 1
  · exact (Finset.prod_le_prod (fun i _ => tiny i)).trans (by simp)
  push Not at tiny
  obtain ⟨j,hj⟩ := tiny
  let a := ∏ i ∈ Finset.univ.erase j, w i
  have val : a * w j = Nat.find ex :=
    (Finset.prod_erase_mul _ w (Finset.mem_univ j)).trans eq
  have pos : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega,zero_mul] at val
    omega
  let v (i : J) := if i = j then w j - 1 else w i
  have smaller : (∏ i, v i) = a * (w j - 1) := by
    rw [← Finset.prod_erase_mul _ v (Finset.mem_univ j)]
    congr 1
    · exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
    · simp [v]
  have low : a * (w j - 1) ≤ m := by
    by_contra! large
    have ok : ∀ i, v i ≤ u i := by
      intro i
      by_cases h : i = j
      · subst i; simpa [v] using (Nat.sub_le (w j) 1).trans (cap j)
      · simpa [v,h] using cap i
    have min := Nat.find_min' ex (show P (a * (w j - 1)) from ⟨v,ok,large,smaller⟩)
    rw [← val] at min
    exact (Nat.mul_lt_mul_of_pos_left (show w j - 1 < w j by omega) pos).not_ge min
  rw [eq,← val]
  have h := Nat.mul_le_mul_left a (show w j ≤ 2 * (w j - 1) by omega)
  rw [mul_left_comm] at h
  exact h.trans ((Nat.mul_le_mul_left _ low).trans (le_max_right _ _))

variable {d : ℕ} {b : Finset (Fin d)}

theorem boxCost_mono (σ : Fin d → Bool) {w u : b → ℕ} (le : ∀ i, w i ≤ u i)
    (h : Arena d → ℝ) (r : ℝ) : boxCost b σ w h r ≤ boxCost b σ u h r :=
  min_le_min (Finset.prod_le_prod fun i _ => le i.val)
    (Finset.prod_le_prod fun i _ => le i.val)

theorem boxCost_pinned (σ : Fin d → Bool) (w : b → ℕ) (j : b) (pin : ∀ i, i ≠ j → w i ≤ 1)
    (h : Arena d → ℝ) (r : ℝ) : boxCost b σ w h r ≤ 1 := by
  unfold boxCost
  by_cases side : h (tipAt j (σ j)) < r
  · refine (min_le_right _ _).trans ?_
    apply Finset.prod_le_one
    exact fun i _ => pin i.val (fun e => i.property (e.symm ▸ side))
  · refine (min_le_left _ _).trans ?_
    apply Finset.prod_le_one
    exact fun i _ => pin i.val (fun e => side (e ▸ i.property))

theorem fit_box (u : J → ℕ) (m : ℕ) (room : m < ∏ i, u i) :
    ∃ w : J → ℕ, (∀ i, w i ≤ u i) ∧ m < (∏ i, w i) ∧ (∏ i, w i) ≤ max 1 (2*m) ∧
      ((∃ j, m < u j) → ∃ j, ∀ i, i ≠ j → w i ≤ 1) := by
  classical
  by_cases single : ∃ j, m < u j
  · obtain ⟨j,hj⟩ := single
    let w (i : J) := if i = j then m+1 else 1
    have val : (∏ i, w i) = m+1 := by simp [w]
    refine ⟨w,?_,by omega,by omega,fun _ => ⟨j,fun i h => by simp [w,h]⟩⟩
    intro i
    by_cases e : i = j
    · subst i; simpa [w] using hj
    have pos : 0 < u i := by
      by_contra! h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Nat.eq_zero_of_le_zero h)] at room
      omega
    simpa [w,e] using Nat.succ_le_of_lt pos
  obtain ⟨w,le,lt,vol⟩ := thin_box u m room
  exact ⟨w,le,lt,vol,fun h => (single h).elim⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
