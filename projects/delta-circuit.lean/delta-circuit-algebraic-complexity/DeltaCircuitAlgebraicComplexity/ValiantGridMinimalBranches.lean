import DeltaCircuitAlgebraicComplexity.ValiantGridConstantObstruction

/-! Minimize the number of branches over all persistent positive discounts.
Every smaller count then fails uniformly beyond a common threshold. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {K : Type} [Field K] {d k n : ℕ} {γ : ℝ}

def discounted (d : ℕ) (K : Type) [Field K] (γ : ℝ) (n k : ℕ) : Prop :=
  UnderCap 1 (copies (fullBlock d K) n) (Real.exp ((2*d-γ)*n)) k

def recurring (d : ℕ) (K : Type) [Field K] (k : ℕ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ N : ℕ, ∃ n ≥ N, discounted d K γ n k

theorem discounted.two_le (a : discounted d K γ n k) (hγ : 0 < γ) (hn : 0 < n) :
    2 ≤ k := by
  have pos := block_terms_pos zero_lt_one a
  by_contra! small
  have eq : k = 1 := by omega
  subst k
  have le := (((full_targets d K 1).copies n).one_iff zero_lt_one).mp a
  rw [div_one,← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp] at le
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  linarith only [le,mul_pos hγ p]

theorem smaller_eventually {η : ℝ} (hη : 0 < η)
    (minimal : ∀ j < k, ¬ recurring d K j) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j < k, ¬ discounted d K η n j := by
  induction k with
  | zero => exact ⟨0,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨N,all⟩ := ih fun j hj => minimal j (Nat.lt_succ_of_lt hj)
    have stop : ∃ M : ℕ, ∀ n ≥ M, ¬ discounted d K η n k := by
      by_contra! yes
      exact minimal k (Nat.lt_succ_self _) ⟨η,hη,yes⟩
    obtain ⟨M,last⟩ := stop
    refine ⟨max N M,fun n hn j hj => ?_⟩
    obtain ⟨a,b⟩ := max_le_iff.mp hn
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
    · exact last n b
    · exact all n a j lt

theorem minimal_recurrence (a : ∃ k, recurring d K k) :
    ∃ k ≥ 2, ∃ γ : ℝ, 0 < γ ∧ ∀ η : ℝ, 0 < η → ∀ N : ℕ, ∃ n ≥ N,
      discounted d K γ n k ∧ ∀ j < k, ¬ discounted d K η n j := by
  classical
  obtain ⟨γ,pos,all⟩ := Nat.find_spec a
  obtain ⟨n,hn,t⟩ := all 1
  refine ⟨Nat.find a,t.two_le pos hn,γ,pos,?_⟩
  intro η hp N
  obtain ⟨M,stop⟩ := smaller_eventually (d := d) (K := K) (k := Nat.find a) hp
    (fun _ hj => Nat.find_min a hj)
  obtain ⟨m,hm,cheap⟩ := all (max N M)
  exact ⟨m,(max_le_iff.mp hm).1,cheap,stop m (max_le_iff.mp hm).2⟩

theorem recurrence_of_no_separation (h : ¬ VF K ⊂ VBP K) :
    ∃ M : ℕ, ∀ s ≥ M, ∀ d : ℕ, 0 < d → 4^s ≤ d+1 → ∃ k, recurring d K k := by
  obtain ⟨M,cheap⟩ := constant_of_no_separation h
  refine ⟨M+1,?_⟩
  intro s hs d hd fit
  have pos : 0 < allowance d s := by
    have sp : 0 < s := by omega
    unfold allowance
    positivity
  obtain ⟨k,N,all⟩ := cheap s (by omega) d hd fit (allowance d s/4) (by linarith)
  exact ⟨k,_,by positivity,fun m => ⟨max m N,le_max_left _ _,all _ (le_max_right _ _)⟩⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
