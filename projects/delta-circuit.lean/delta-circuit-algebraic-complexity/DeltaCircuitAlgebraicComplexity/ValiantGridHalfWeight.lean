import DeltaCircuitAlgebraicComplexity.ValiantGridSubsetCover

/-! Read half the copies of the first crossed wire. On either crossed
cut the second wire pays for the first, leaving a net gain of m bits. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ}

def halfWeight (i : Fin d) (m : ℕ) (e : Fin d) := if e = i then m else m + m

theorem half_weight_bound (i e : Fin d) (m : ℕ) :
    m ≤ halfWeight i m e ∧ halfWeight i m e ≤ m+m := by
  unfold halfWeight
  split <;> omega

theorem half_labels (i j : Fin d) (ne : i ≠ j) (m : ℕ) (a : Bool ⊕ Fin d) :
    (∏ e, wireLabels e true (mixedCut i j a) 1 ^ halfWeight i m e) * 2^m ≤
      2^(∑ e, halfWeight i m e) := by
  let w := halfWeight i m
  let cost (e : Fin d) := wireLabels e true (mixedCut i j a) 1 ^ w e
  have total : (∏ e, (2:ℕ)^w e) = 2^(∑ e, w e) := by rw [Finset.prod_pow_eq_pow_sum]
  change (∏ e, cost e) * 2^m ≤ 2^(∑ e, w e)
  rw [← total]
  cases a with
  | inr k =>
    rw [← Finset.mul_prod_erase _ cost (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ (fun e => (2:ℕ)^w e) (Finset.mem_univ k),mul_right_comm]
    apply Nat.mul_le_mul
    · have ck : cost k = 1 := by
        simp [cost,wireLabels,mixedCut,isolateTip,tipAt]
      rw [ck,one_mul]
      exact Nat.pow_le_pow_right (by decide) (half_weight_bound i k m).1
    · apply Finset.prod_le_prod
      intro e he
      have ek := (Finset.mem_erase.mp he).1
      simp [cost,wireLabels,mixedCut,isolateTip,tipAt,ek]
  | inl b =>
    have hi : i ∈ (Finset.univ : Finset (Fin d)).erase j := Finset.mem_erase.mpr
      ⟨ne,Finset.mem_univ _⟩
    have cj : cost j = 1 := by
      simp [cost,wireLabels,mixedCut,routeCut,tipAt,ne.symm]
    have ci : cost i ≤ 2^(m+m) := by
      cases b
      · simp [cost,wireLabels,mixedCut,routeCut,tipAt,ne,w,halfWeight,pow_add,← mul_pow]
      · simp [cost,wireLabels,mixedCut,routeCut,tipAt,ne,w,halfWeight]
        exact Nat.succ_le_of_lt (by positivity)
    rw [← Finset.mul_prod_erase _ cost (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ (fun e => (2:ℕ)^w e) (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ cost hi,
      ← Finset.mul_prod_erase _ (fun e => (2:ℕ)^w e) hi,cj,one_mul,mul_right_comm,← mul_assoc]
    apply Nat.mul_le_mul
    · have wi : w i = m := by simp [w,halfWeight]
      have wj : w j = m+m := by simp [w,halfWeight,ne.symm]
      rw [wi,wj]
      exact Nat.mul_le_mul_right _ ci
    · apply Finset.prod_le_prod
      intro e he
      obtain ⟨ei,hj⟩ := Finset.mem_erase.mp he
      have ej := (Finset.mem_erase.mp hj).1
      simp [cost,wireLabels,mixedCut,routeCut,tipAt,ei,ej]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
