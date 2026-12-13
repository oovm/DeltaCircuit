import DeltaCircuitAlgebraicComplexity.ValiantGridSurvivorRank

/-! Select one occurrence meeting every eliminated endpoint threshold and
all exposed cuts of the remaining axes, without interchanging extrema. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d N : ℕ} {K I : Type} [Field K] [Fintype I] {z : I → Format (Arena d) K}

theorem small_total (s : Finset I) (f : I → ℕ) {q : ℕ} (pos : 0 < q)
    (small : ∀ a ∈ s, Fintype.card I * f a < q) : ∑ a ∈ s, f a < q := by
  by_cases empty : s.Nonempty
  · obtain ⟨a,ha,high⟩ := Finset.exists_max_image s f empty
    have le := Finset.sum_le_sum high
    rw [Finset.sum_const,smul_eq_mul] at le
    exact (le.trans (Nat.mul_le_mul_right _ (Finset.card_le_univ s))).trans_lt (small a ha)
  · rw [Finset.not_nonempty_iff_eq_empty.mp empty,Finset.sum_empty]
    exact pos

theorem FromFamily.common_survivor (src : FromFamily (copies (fullBlock d K) N) z)
    (s : Finset (Fin d)) (σ : Fin d → Bool) :
    ∃ a, (∀ i ∈ s, 2^N ≤ Fintype.card I * levelRank (isolateTip i) 1 (z a)) ∧
      ∀ h t, exposes sᶜ σ h t → 2^(N*sᶜ.card) ≤ Fintype.card I * levelRank h t (z a) := by
  classical
  let g (i : Fin d) := Finset.univ.filter fun a =>
    Fintype.card I * levelRank (isolateTip i) 1 (z a) < 2^N
  have low (i) (_ : i ∈ s) : (∑ a ∈ g i, levelRank (isolateTip i) 1 (z a)) < 2^N :=
    small_total _ _ (by positivity) fun _ ha => (Finset.mem_filter.mp ha).2
  by_contra fail
  have bad (a) (ha : a ∈ survivors g s) :
      ∃ h t, exposes sᶜ σ h t ∧ Fintype.card I * levelRank h t (z a) < 2^(N*sᶜ.card) := by
    by_contra! high
    refine fail ⟨a,?_,high⟩
    intro i hi
    exact le_of_not_gt fun lt => (Finset.mem_filter.mp ha).2 i hi
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩)
  choose! h t ok small using bad
  exact (src.survivor_rank g s low σ h t ok).not_gt
    (small_total _ _ (by positivity) small)

theorem FromFamily.all_tips (src : FromFamily (copies (fullBlock d K) N) z) :
    ∃ a, ∀ i, 2^N ≤ Fintype.card I * levelRank (isolateTip i) 1 (z a) := by
  obtain ⟨a,high,_⟩ := src.common_survivor Finset.univ (fun _ => true)
  exact ⟨a,fun i => high i (Finset.mem_univ _)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
