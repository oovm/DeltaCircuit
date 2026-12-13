import DeltaCircuitAlgebraicComplexity.ValiantGridRepeatDiscount

/-! One discounted block works at every larger size. The uncompressed
residue occupies less than half of the copies, with no extra branches. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d n N : ℕ} {K : Type} [Field K] {δ ε : ℝ}

theorem residue_bound (hN : 0 < N) (hn : N ≤ n) : 2 * (n%N) ≤ n := by
  have h := Nat.mod_lt n hN
  have pos : 1 ≤ n/N := (Nat.le_div_iff_mul_le hN).mpr (by simpa using hn)
  have le := Nat.le_mul_of_pos_right N pos
  have eq := Nat.div_add_mod n N
  omega

theorem SparseDiscount.tile (h : SparseDiscount d K δ ε N)
    (hd : 0 ≤ δ) (he : 0 < ε) (hn : N ≤ n) : SparseDiscount d K (δ/2) ε n := by
  have hN := h.positive
  obtain ⟨k,lt,cap⟩ := h
  have target : Targets d K 1 (fullBlock d K) (Real.exp (2*d)) := by
    have t := full_targets d K 1
    rw [div_one,← Real.exp_nat_mul,mul_comm] at t
    exact t
  have tiled := cap.tile target n
  have parts : (N:ℝ) * (n/N : ℕ) + (n%N : ℕ) = n := by
    exact_mod_cast Nat.div_add_mod n N
  have half : (2:ℝ) * (n%N : ℕ) ≤ n := by exact_mod_cast residue_bound hN hn
  have le : (2*d-δ)*(N:ℝ)*(n/N : ℕ) + 2*d*(n%N : ℕ) ≤ (2*d-δ/2)*(n:ℝ) := by
    linarith only [congrArg (fun x : ℝ => (2*d-δ)*x) parts,
      mul_le_mul_of_nonneg_left half hd]
  have rate : ε * N * (n/N : ℕ) ≤ ε * n := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) (n%N)]) he.le
  refine ⟨k^(n/N),?_,?_⟩
  · rw [Nat.cast_pow]
    have pos : 0 < n/N := Nat.div_pos hn hN
    apply (pow_lt_pow_left₀ lt (Nat.cast_nonneg k) pos.ne').trans_le
    rw [← Real.exp_nat_mul,mul_comm]
    exact Real.exp_le_exp.mpr rate
  · let x := copies (fullBlock d K) n
    let := x.finite
    exact Capped.enlarge (A := x.alphabet) (x := x.data) tiled (Real.exp_le_exp.mpr le)

theorem eventual_of_no_separation (h : ¬ VF K ⊂ VBP K) :
    ∃ M : ℕ, ∀ d ≥ M, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧
      ∀ n ≥ N, SparseDiscount d K (tolerance d / 4) ε n := by
  obtain ⟨M,all⟩ := sparse_of_no_separation h
  refine ⟨M,fun d hd ε he => ?_⟩
  obtain ⟨N,one⟩ := all d hd ε he
  refine ⟨N,one.positive,fun n hn => ?_⟩
  rw [show tolerance d / 4 = tolerance d / 2 / 2 by ring]
  exact one.tile (half_pos (tolerance_pos d)).le he hn

theorem separation_of_sparse_obstruction (h : ∀ M : ℕ, ∃ d ≥ M, ∃ ε : ℝ, 0 < ε ∧
    ∀ N : ℕ, ∃ n ≥ N, ¬ SparseDiscount d K (tolerance d / 4) ε n) :
    VF K ⊂ VBP K := by
  by_contra no
  obtain ⟨M,all⟩ := eventual_of_no_separation no
  obtain ⟨d,hd,ε,he,hard⟩ := h M
  obtain ⟨N,_,tile⟩ := all d hd ε he
  obtain ⟨n,hn,bad⟩ := hard N
  exact bad (tile n hn)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
