import DeltaCircuitAlgebraicComplexity.ValiantAmplifyNative

/-! An ordinary chain of distinct independent matrices is already a robust separation witness. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
open MvPolynomial Finset
open scoped Classical

open Chain
variable {K : Type} [Field K] {n s : ℕ}

theorem levels_nodup (n : ℕ) : (levels n).Nodup := by
  have all : (levels n).toFinset = univ := by
    ext x
    simp only [mem_univ,iff_true,List.mem_toFinset,levels,List.mem_append]
    cases x with
    | inl i =>
      right
      refine List.mem_map.mpr ⟨i,?_,rfl⟩
      cases i <;> simp [slots,List.mem_ofFn]
      exact em _
    | inr z =>
      left
      obtain ⟨i,b⟩ := z
      exact List.mem_flatMap.mpr ⟨i,by simp,by cases b <;> simp⟩
  suffices eq : (levels n).toFinset.card = (levels n).length from
    (Multiset.toFinset_card_eq_card_iff_nodup (m := (levels n : Multiset (Level n)))).mp eq
  rw [all,card_univ,levels_all]

theorem native_gap {q : MvPolynomial ((chain K).vars n) K} (big : 2 ≤ n)
    (small : Formula q s)
    (few : (q - (chain K).poly n).support.card < ((n+1)^2)^depth n) :
    (n+1)^7 ≤ 16*(s+1) := by
  have low := Quartic.quartic (chain_decode small few)
  rw [width] at low
  apply gap_arithmetic (b := 2^depth n*(s+1)) (by omega)
  · simpa [order] using low
  · exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (Nat.succ_ne_zero n))

theorem native_distance (K : Type) [Field K] (a n : ℕ) (large : 16*(a+1) < n+1)
    (q : MvPolynomial ((chain K).vars n) K) (small : Formula q (a*(n+1)^6)) :
    ((n+1)^2)^depth n ≤ (q - (chain K).poly n).support.card := by
  by_contra! few
  have low := native_gap (by omega) small few
  have up := Nat.mul_lt_mul_of_pos_right large (show 0 < (n+1)^6 by positivity)
  rw [← pow_succ'] at up
  have one := Nat.one_le_pow 6 (n+1) (by omega)
  nlinarith

theorem native_excluded (K : Type) [Field K] : chain K ∉ approximate K := by
  rintro ⟨_,a,b,d,h⟩
  obtain ⟨t,fail⟩ := unbounded_exponent b d
  let n := max t (16*(a+1))
  obtain ⟨q,small,close⟩ := h n
  have le := native_distance K a n (by unfold n; omega) q small
  have inc : distance n ≤ ((n+1)^2)^depth n :=
    Nat.pow_le_pow_left (Nat.le_self_pow (by decide) _) _
  exact (fail n (le_max_left ..)).not_ge (inc.trans (le.trans close))

theorem native_witness (K : Type) [Field K] :
    chain K ∈ approximateBranch K ∧ chain K ∉ approximate K :=
  ⟨exact_branch (chain_branch K),native_excluded K⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
