import DeltaCircuitAlgebraicComplexity.ValiantGridKernelSequence

/-! Compress the kernel history to one sublist of the preceding blocks.
The sublist is fixed before the current cut and has fewer than k entries. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d N k : ℕ} {A I K : Type} [Field K] [Fintype A] [Fintype I] [DecidableEq I]
  {s : Finset (Fin d)} {t : Finset I} {z : I → Format (Arena d) K}
  {P : (Arena d → ℝ) → ℝ → ℕ} {σ : Fin d → Bool} {a : I} {n : ℕ} {c B : ℝ}

def remainingBlocks : Finset (Fin d) → List (Finset (Fin d)) → Finset (Fin d)
  | s, [] => s
  | s, b :: l => remainingBlocks (s \ b) l

def groupLoss (σ : Fin d → Bool) (l : List (Finset (Fin d))) (h : Arena d → ℝ) (u : ℝ) :=
  (l.map fun b => splitLoss b σ h u).sum

theorem kernelSteps.prefix_bound (p : List (Finset (Fin d))) {b : Finset (Fin d)}
    {l : List (Finset (Fin d))}
    (src : kernelSteps A z σ a s t P n (p ++ b :: l)) :
    ∃ w : List (Finset (Fin d)), w.Sublist p ∧ w.length ≤ n ∧
      rankPass (remainingBlocks s p) b σ
        (fun h u => (Fintype.card A)^groupLoss σ w h u * P h u)
        (Fintype.card A) (Fintype.card I) (z a) := by
  induction p generalizing s t P n with
  | nil =>
    rw [List.nil_append,kernelSteps] at src
    obtain ⟨_,_,_,_,_,pass,_⟩ := src
    exact ⟨[],List.Sublist.refl _,Nat.zero_le _,by simpa [remainingBlocks,groupLoss] using pass⟩
  | cons x p ih =>
    rw [List.cons_append,kernelSteps] at src
    obtain ⟨g,v,j,cert,count,_,tail⟩ := src
    obtain ⟨w,sub,len,pass⟩ := ih tail
    by_cases empty : g = ∅
    · subst g
      refine ⟨w,sub.cons x,by omega,?_⟩
      intro h u iso
      have small := cert.no_loss h u
      have le : kernelRank x σ v h u * P h u ≤ P h u :=
        (Nat.mul_le_mul_right _ small).trans_eq (one_mul _)
      exact (pass h u iso).trans (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)))
    · refine ⟨x :: w,sub.cons_cons x,?_,?_⟩
      · rw [ite_eq_right empty] at count
        rw [List.length_cons]; omega
      intro h u iso
      have le := kernelRank_le σ v h u
      have mul := Nat.mul_le_mul_left ((Fintype.card A)^groupLoss σ w h u)
        (Nat.mul_le_mul_right (P h u) le)
      rw [← mul_assoc,← mul_assoc,mul_comm ((Fintype.card A)^groupLoss σ w h u)
        ((Fintype.card A)^splitLoss x σ h u),← pow_add] at mul
      rw [mul_assoc ((Fintype.card A)^groupLoss σ w h u) (kernelRank x σ v h u)] at mul
      have eq : groupLoss σ (x :: w) h u = splitLoss x σ h u + groupLoss σ w h u := by
        simp only [groupLoss,List.map_cons,List.sum_cons]
      rw [← eq] at mul
      exact (pass h u iso).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ mul))

def prefixPass (σ : Fin d → Bool) (l : List (Finset (Fin d))) (q k : ℕ)
    (y : Format (Arena d) K) : Prop :=
  ∀ p b r, l = p ++ b :: r → ∃ w : List (Finset (Fin d)), w.Sublist p ∧ w.length < k ∧
    paidBlock (remainingBlocks Finset.univ p) b σ (groupLoss σ w) q k y

omit [DecidableEq I] in
theorem FromFamily.prefix_pass (src : FromFamily (copies (fullBlock d K) N) z)
    (σ : Fin d → Bool) (l : List (Finset (Fin d))) (valid : disjointSteps Finset.univ l) :
    ∃ a, prefixPass σ l (2^N) (Fintype.card I) (z a) := by
  classical
  obtain ⟨Q,fq,card,history⟩ := src.kernel_steps
  obtain ⟨i,m,small,ok⟩ := history σ l valid
  refine ⟨i,fun p b r eq => ?_⟩
  rw [eq] at ok
  obtain ⟨w,sub,len,pass⟩ := kernelSteps.prefix_bound p ok
  exact ⟨w,sub,len.trans_lt small,by simpa only [rankPass,paidBlock,mul_one,card] using pass⟩

theorem prefix_sources (src : UnderCap c (copies (fullBlock d K) N) B k) :
    ∃ z : Fin k → Format (Arena d) K, FromFamily (copies (fullBlock d K) N) z ∧
      (∀ a, ∃ p, Stock d K c (z a) p ∧ p ≤ B) ∧
      ∀ (σ : Fin d → Bool) (l : List (Finset (Fin d))), disjointSteps Finset.univ l →
        ∃ a, prefixPass σ l (2^N) k (z a) := by
  obtain ⟨z,f,buy⟩ := indexed_sources src
  exact ⟨z,f,buy,fun σ l valid => by simpa only [Fintype.card_fin] using f.prefix_pass σ l valid⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
