import DeltaCircuitAlgebraicComplexity.ValiantGridMissingSignals

/-! Every ordered pair admits partial refills. The remaining decoder slices
must have high rank even modulo all repairs of the surviving branches. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open JointResponse
variable {d k r : ℕ} {K A : Type} [Field K] [Fintype A]
  {p B q : ℝ} {f : Fin k → Tensor (Arena d) A K} {i j : Fin k}
  {l : Fin k → List (Kind d K)}

theorem enlarge_at (l : Fin k → List (Kind d K)) (i : Fin k) (u : List (Kind d K))
    (cap : ∀ a, mass (l a) ≤ p) :
    ∃ z : Fin k → Format (Arena d) K,
      z i = assemble (u ++ l i) ∧ (∀ a, Locally (z a) (assemble (l a))) ∧
      ∀ a, ∃ t, Single 1 (z a) t ∧ t ≤ Real.exp (p + mass u) := by
  let w (a : Fin k) := if a = i then u ++ l a else l a
  have nonneg : 0 ≤ mass u := by
    rw [mass_eq]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (Nat.cast_nonneg _) a.nonneg
  refine ⟨fun a => assemble (w a),by simp [w],?_,?_⟩
  · intro a
    apply cover_list
    intro x
    by_cases eq : a = i <;> simp [w,eq,List.count_append]
  · intro a
    refine ⟨_,⟨_,buy_list (w a),.id _⟩,Real.exp_le_exp.mpr ?_⟩
    by_cases eq : a = i
    · rw [show w a = u ++ l a from ite_eq_left eq,
        show mass (u ++ l a) = mass u + mass (l a) by simp [mass]]
      linarith [cap a]
    · rw [show w a = l a from ite_eq_right eq]
      exact (cap a).trans (le_add_of_nonneg_right nonneg)

theorem Essential.repair_tradeoff (ess : Essential (Real.exp B) f) (ne : i ≠ j)
    (bit : Single 1 (allBit d K) q) (cap : ∀ a, mass (l a) ≤ p)
    (W : Fin k → Submodule K (Tensor (Arena d) A K))
    (free : ∀ a, FreeSpace (assemble (l a)) (W a)) (base : ∀ a, f a ∈ W a)
    (u : List (Kind d K)) (room : p + mass u ≤ B)
    (pay : p + mass u + r * Real.log q ≤ B)
    {J : Type} [Fintype J] (v : J → Tensor (Arena d) A K)
    (maps : ∀ b, Locally (assemble (u ++ l i)) (box (v b)))
    (modulo : f j - ∑ b, v b ∈ repairSpace W (Finset.univ.erase j)) :
    2^r ≤ residualRank (repairSpace W (Finset.univ.erase j)) v := by
  obtain ⟨z,eq,loc,buy⟩ := enlarge_at l i u cap
  have bill : q^r * Real.exp (p + mass u) ≤ Real.exp B := by
    conv_lhs => lhs; lhs; rw [← Real.exp_log bit.pos]
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,add_comm]
    exact pay
  exact ess.residual_lower ne bit buy (Real.exp_le_exp.mpr room) bill W
    (fun a x hx => (loc a).comp (free a x hx)) base v (by rw [eq]; exact maps) modulo

theorem Essential.missing_rank (ess : Essential (Real.exp B) f) (ne : i ≠ j)
    (bit : Single 1 (allBit d K) q) (cap : ∀ a, mass (l a) ≤ p)
    (W : Fin k → Submodule K (Tensor (Arena d) A K))
    (free : ∀ a, FreeSpace (assemble (l a)) (W a)) (base : ∀ a, f a ∈ W a)
    (u : List (Kind d K)) (room : p + mass u ≤ B)
    (pay : p + mass u + r * Real.log q ≤ B) :
    ∃ v : Fin (2^(missingList (u ++ l i) (l j)).length) → Tensor (Arena d) A K,
      (∑ b, v b) = f j ∧ (∀ b, Locally (assemble (u ++ l i)) (box (v b))) ∧
      2^r ≤ residualRank (repairSpace W (Finset.univ.erase j)) v := by
  obtain ⟨v,sum,maps⟩ := expand_against (u ++ l i) (l j) (free j _ (base j))
  refine ⟨v,sum,maps,ess.repair_tradeoff ne bit cap W free base u room pay v maps ?_⟩
  rw [sum,sub_self]
  exact Submodule.zero_mem _

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
