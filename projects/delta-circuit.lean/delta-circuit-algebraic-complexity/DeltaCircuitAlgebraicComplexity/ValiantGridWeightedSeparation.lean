import DeltaCircuitAlgebraicComplexity.ValiantGridHalfWeight

/-! The same discounted family passes every pinned subset test but
cannot sum to the target. Half weight on one coordinate exposes the gap. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d m : ℕ} {K : Type} [Field K] {c : ℝ}

theorem half_exclusion (i j : Fin d) (ne : i ≠ j) (large : d+2 < 2^m)
    (z : Bool ⊕ Fin d → Format (Arena d) K)
    (one : ∀ a, levelRank (mixedCut i j a) 1 (z a) = 1) :
    ¬FromFamily (copies (fullBlock d K) (m+m)) z := by
  intro f
  let w := halfWeight i m
  let q := (2:ℕ)^(∑ e, w e)
  let cost (a : Bool ⊕ Fin d) := ∏ e, wireLabels e true (mixedCut i j a) 1 ^ w e
  have total : q ≤ ∑ a, cost a := by
    have le := f.weighted_sum (fun _ => true) w (fun e => (half_weight_bound i e m).2)
      (mixedCut i j) (fun _ => 1)
    simp only [one,mul_one] at le
    exact le
  have cap : (∑ a, cost a) * 2^m ≤ (d+2) * q := by
    rw [Finset.sum_mul]
    apply le_trans (Finset.sum_le_sum fun a _ => half_labels i j ne m a)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_sum,Fintype.card_bool,
      Fintype.card_fin,smul_eq_mul,add_comm 2 d]
    exact le_rfl
  have strict : (d+2) * q < q * 2^m := by
    rw [mul_comm q]
    exact Nat.mul_lt_mul_of_pos_right large (by unfold q; positivity)
  exact strict.not_ge ((Nat.mul_le_mul_right _ total).trans cap)

theorem weighted_separation (K : Type) [Field K] (hc : 0 < c) (hd : 3 ≤ d) :
    ∃ r : ℝ, 0 < r ∧ r < Real.exp (2/c)^d ∧ ∀ m : ℕ, d+2 < 2^m →
      ∃ z : Bool ⊕ Fin d → Format (Arena d) K,
        (∀ a, ∃ p, Stock d K c (z a) p ∧ p ≤ r^(m+m)) ∧
        SubsetCover z (m+m) ∧ ¬FromFamily (copies (fullBlock d K) (m+m)) z := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have ne : i ≠ j := by intro e; have a := congrArg Fin.val e; simp [i,j] at a
  obtain ⟨r,pos,lt,ex⟩ := subset_example K hc hd i j ne
  refine ⟨r,pos,lt,fun m large => ?_⟩
  obtain ⟨z,s,cover,one⟩ := ex (m+m)
  exact ⟨z,s,cover,half_exclusion i j ne large z one⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
