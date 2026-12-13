import DeltaCircuitAlgebraicComplexity.ValiantGridIncidenceForest

/-! A conflict must survive deletion of any set of terms whose thin
tests still keep the total residual capacity strictly below one. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {I K : Type} [Fintype I] [Field K]
  {c p : ℝ} {y : Format (Arena d) K} {z : I → Format (Arena d) K}
  {g : I → Arena d → ℝ} {u : I → ℝ}

theorem Targets.partial_parity (a : Targets d K c y p) (f : FromFamily y z)
    (s : Finset I) (m : I → ℕ)
    (active : ∀ i ∈ s, 2^(m i) * levelRank (g i) (u i) (z i) ≤ levelRank (g i) (u i) y)
    (rest : ∀ i ∉ s, ThinLoss (z i) y (m i))
    (small : (∑ i, bitFraction (m i)) < 1) :
    OddIncidence (fun i : s => g i.val) (fun i : s => u i.val) := by
  rw [odd_iff_incompatible]
  rintro ⟨σ,ok⟩
  apply small.not_ge
  apply a.deficit_sum (σ := σ) f m
  intro i
  by_cases hi : i ∈ s
  · exact ⟨g i,u i,ok ⟨i,hi⟩,active i hi⟩
  · exact (rest i hi).deficit σ

theorem Targets.pruned_parity (a : Targets d K c y p) (f : FromFamily y z)
    (s : Finset I) (m : I → ℕ)
    (active : ∀ i ∈ s, 2^(m i) * levelRank (g i) (u i) (z i) ≤ levelRank (g i) (u i) y)
    (rest : ∀ i ∉ s, ThinLoss (z i) y (m i))
    (leaf : LeafProperty (fun i : s => g i.val) (fun i : s => u i.val)) :
    1 ≤ ∑ i, bitFraction (m i) :=
  le_of_not_gt fun small => leaf.no_odd (a.partial_parity f s m active rest small)

theorem Targets.partial_ratios (a : Targets d K c y p) (f : FromFamily y z)
    [DecidableEq I] (s : Finset I) (m : I → ℕ)
    (rest : ∀ i ∉ s, ThinLoss (z i) y (m i))
    (small : (∑ i, if i ∈ s then
      (levelRank (g i) (u i) (z i) : ℝ) / levelRank (g i) (u i) y
      else bitFraction (m i)) < 1) :
    OddIncidence (fun i : s => g i.val) (fun i : s => u i.val) := by
  rw [odd_iff_incompatible]
  rintro ⟨σ,ok⟩
  obtain ⟨w,total,cap⟩ := a.allocate f σ
  refine small.not_ge (total.trans (Finset.sum_le_sum fun i _ => ?_))
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi]
    have pos : (0:ℝ) < levelRank (g i) (u i) y := by exact_mod_cast a.binary.pos _ _
    exact (le_div_iff₀ pos).mpr ((cap i).compatible (ok ⟨i,hi⟩))
  · rw [ite_eq_right hi]
    exact (cap i).fraction a.binary ((rest i hi).deficit σ)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
