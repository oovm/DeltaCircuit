import DeltaCircuitAlgebraicComplexity.ValiantGridSliceElimination

/-! All weighted rank allocations can hold at an exponential discount.
The same four stocks fail the two-wire cancellation criterion. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d m : ℕ} {K : Type} [Field K] {c : ℝ}

theorem four_exclusion (i j : Fin d) (ne : i ≠ j) (big : 3 < 2^m)
    {z : Bool ⊕ Bool → Format (Arena d) K}
    (small : ∀ a, levelRank (fourCuts i j a) 1 (z a) ≤ 2^(2*m)) :
    ¬FromFamily (copies (fullBlock d K) (3*m)) z := by
  intro f
  let s : Finset (Bool ⊕ Bool) := {.inr false}
  have gap : 3 * 2^(2*m) < 2^(3*m) := by
    rw [show 3*m = m + 2*m by omega,pow_add]
    exact Nat.mul_lt_mul_of_pos_right big (by positivity)
  have low : (∑ a ∈ s, levelRank (isolateTip i) 1 (z a)) < 2^(3*m) := by
    rw [show s = {Sum.inr false} from rfl,Finset.sum_singleton]
    have le : levelRank (isolateTip i) 1 (z (.inr false)) ≤ 2^(2*m) := small (.inr false)
    exact le.trans_lt ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans_lt gap)
  have good : ∀ a ∈ sᶜ, Faces (fourCuts i j a) 1 j true := by
    rintro (b | (_ | _)) h
    · exact routeCut_face i j ne b
    · simp [s] at h
    · change Faces (isolateTip j) 1 j true
      simp [Faces,isolateTip,tipAt]
  have le := f.slice_elimination i j ne s low (fourCuts i j) (fun _ => 1) good
  have cap := le.trans (Finset.sum_le_sum fun a _ => small a)
  have card : sᶜ.card = 3 := by decide
  rw [Finset.sum_const,smul_eq_mul,card] at cap
  exact gap.not_ge cap

theorem weighted_barrier_family (K : Type) [Field K] (hc : 0 < c) (hd : 3 ≤ d) :
    ∃ r : ℝ, 0 < r ∧ r < (Real.exp (2/c)^d)^3 ∧ ∀ m : ℕ, 3 < 2^m →
      ∃ z : Bool ⊕ Bool → Format (Arena d) K,
        (∀ a, ∃ p, Stock d K c (z a) p ∧ p ≤ r^m) ∧ WeightedCover z (3*m) ∧
        ¬FromFamily (copies (fullBlock d K) (3*m)) z := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have ne : i ≠ j := by intro eq; have h := congrArg Fin.val eq; simp [i,j] at h
  obtain ⟨r,pos,lt,all⟩ := four_weighted K hc hd i j ne
  refine ⟨r,pos,lt,fun m big => ?_⟩
  obtain ⟨z,buy,cover,small⟩ := all m
  exact ⟨z,buy,cover,four_exclusion i j ne big small⟩

theorem weighted_barrier (K : Type) [Field K] (hc : 0 < c) (hd : 3 ≤ d)
    {D : ℝ} (hD : 0 < D) :
    ∃ (N : ℕ) (B : ℝ) (z : Bool ⊕ Bool → Format (Arena d) K), 0 < B ∧
      D * (4 * B) < (Real.exp (2/c)^d)^N ∧ (∀ a, ∃ p, Stock d K c (z a) p ∧ p ≤ B) ∧
      WeightedCover z N ∧ ¬FromFamily (copies (fullBlock d K) N) z := by
  obtain ⟨r,pos,lt,all⟩ := weighted_barrier_family K hc hd
  let P := (Real.exp (2/c)^d)^3
  have pp : 0 < P := by unfold P; positivity
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1/(D*4) by positivity)
    ((div_lt_one pp).mpr lt)
  have small := (pow_le_pow_of_le_one (div_pos pos pp).le
    ((div_lt_one pp).mpr lt).le (show n ≤ n+2 by omega)).trans_lt hn
  rw [div_pow,div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at small
  have big : 3 < 2^(n+2) := lt_of_lt_of_le (by decide : 3 < 2^2)
    (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨z,buy,cover,bad⟩ := all (n+2) big
  refine ⟨3*(n+2),r^(n+2),z,by positivity,?_,buy,cover,bad⟩
  rw [pow_mul,← mul_assoc,mul_comm (D*4)]
  exact small

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
