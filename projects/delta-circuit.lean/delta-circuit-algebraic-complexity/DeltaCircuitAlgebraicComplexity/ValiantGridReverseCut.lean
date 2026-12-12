import DeltaCircuitAlgebraicComplexity.ValiantGridOrientationCover

/-! Reversing all endpoint choices does not require a new summand:
complement the cut, including all of its internal sites. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Matrix
variable {d k : ℕ} {K : Type} [Field K] {y z : Format (Arena d) K}
  {σ : Fin d → Bool} {h g : Arena d → ℝ} {t u : ℝ}

theorem levelRank_opposite_le (z : Format (Arena d) K)
    (opp : ∀ i, h i < t ↔ ¬g i < u) : levelRank h t z ≤ levelRank g u z := by
  let := z.finite
  let e := Equiv.sumCompl fun i => h i < t
  let f := Equiv.sumCompl fun i => g i < u
  let l := fun (a : {i // h i < t} → z.alphabet) (i : {i // ¬g i < u}) =>
    a ⟨i.val,(opp i.val).mpr i.property⟩
  let r := fun (b : {i // ¬h i < t} → z.alphabet) (i : {i // g i < u}) =>
    b ⟨i.val,fun m => (opp i.val).mp m i.property⟩
  have eq : Cut.flat e z.data = (Cut.flat f z.data).transpose.submatrix l r := by
    ext a b
    apply congrArg z.data
    funext i
    obtain ⟨i | i,rfl⟩ := f.surjective i
    · have hi : ¬h i.val < t := fun m => (opp i.val).mp m i.property
      have se : e (.inr ⟨i.val,hi⟩) = f (.inl i) := rfl
      rw [Cut.join,Cut.join,Equiv.symm_apply_apply,← se,Equiv.symm_apply_apply]
      rfl
    · have hi := (opp i.val).mpr i.property
      have se : e (.inl ⟨i.val,hi⟩) = f (.inr i) := rfl
      rw [Cut.join,Cut.join,Equiv.symm_apply_apply,← se,Equiv.symm_apply_apply]
      rfl
  change (Cut.flat e z.data).rank ≤ (Cut.flat f z.data).rank
  rw [eq]
  exact (rank_submatrix_le _ _ _).trans_eq (rank_transpose _)

theorem levelRank_opposite (z : Format (Arena d) K)
    (opp : ∀ i, h i < t ↔ ¬g i < u) : levelRank h t z = levelRank g u z := by
  refine le_antisymm (levelRank_opposite_le z opp) (levelRank_opposite_le z ?_)
  intro i
  rw [opp,not_not]

def reverseChoice (σ : Fin d → Bool) (e : Fin d) := !(σ e)

theorem Handles.reverse (a : Handles σ z y k) : Handles (reverseChoice σ) z y k := by
  intro h t aligned
  let g : Arena d → ℝ := fun i => if h i < t then 1 else 0
  have opp (i : Arena d) : g i < 1 ↔ ¬h i < t := by
    by_cases b : h i < t <;> simp [g,b]
  have rev : Aligned σ g 1 := by
    intro e
    rw [opp,opp]
    apply mt
    simpa only [reverseChoice,Bool.not_not] using aligned e
  have b := a g 1 rev
  rwa [levelRank_opposite y opp,levelRank_opposite z opp] at b

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
