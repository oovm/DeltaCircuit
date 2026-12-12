import DeltaCircuitAlgebraicComplexity.ValiantGridOrientationPrice

/-! One probe allocates rank to every term of an ordinary sum.
The same allocation works on all aligned cuts and their complements. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Matrix
variable {d : ℕ} {K I Q A : Type} [Field K] [Fintype I] [Fintype Q]
  {y z : Format (Arena d) K} {σ : Fin d → Bool} {a : ℝ}

def ShareBound (σ : Fin d → Bool) (z y : Format (Arena d) K) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∀ h t, Aligned σ h t →
    a * levelRank h t y ≤ (levelRank h t z : ℝ)

theorem ShareBound.reverse (b : ShareBound σ z y a) :
    ShareBound (reverseChoice σ) z y a := by
  refine ⟨b.1,?_⟩
  intro h t aligned
  let g : Arena d → ℝ := fun i => if h i < t then 1 else 0
  have opp (i : Arena d) : g i < 1 ↔ ¬h i < t := by
    by_cases e : h i < t <;> simp [g,e]
  have rev : Aligned σ g 1 := by
    intro e
    rw [opp,opp]
    apply mt
    simpa only [reverseChoice,Bool.not_not] using aligned e
  have le := b.2 g 1 rev
  rwa [levelRank_opposite y opp,levelRank_opposite z opp] at le

theorem ShareBound.source (b : ShareBound σ z y a) {u : Format (Arena d) K}
    (m : Locally u z) : ShareBound σ u y a := by
  let := u.finite
  let := z.finite
  change Restricts u.data z.data at m
  refine ⟨b.1,fun h t al => (b.2 h t al).trans ?_⟩
  have le := Cut.monotone (Equiv.sumCompl fun i => h i < t) m
  exact Nat.cast_le.mpr le

omit [Fintype I] in
theorem sample_rank_total (w : Q → Q → Arena d → A) (f : I → Tensor (Arena d) A K)
    (s : Finset I) :
    (sampled w (∑ i ∈ s, f i)).rank ≤ ∑ i ∈ s, (sampled w (f i)).rank := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have eq : sampled w (0 : Tensor (Arena d) A K) = 0 := rfl
    simp [eq]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (rank_plus (sampled w (f i)) (sampled w (∑ j ∈ s, f j))).trans
      (Nat.add_le_add_left ih _)

theorem Oriented.allocate (o : Oriented σ y)
    (f : I → Tensor (Arena d) y.alphabet K) (sum : ∑ i, f i = y.data) :
    ∃ a : I → ℝ, 1 ≤ ∑ i, a i ∧ ∀ i, ShareBound σ (rebox y (f i)) y (a i) := by
  obtain ⟨Q,fq,w,pos,full,tile⟩ := o
  have qp : 0 < (Fintype.card Q : ℝ) := by exact_mod_cast pos
  refine ⟨fun i => (sampled w (f i)).rank / (Fintype.card Q : ℝ),?_,?_⟩
  · have le := sample_rank_total w f Finset.univ
    rw [sum,full] at le
    rw [← Finset.sum_div,one_le_div qp]
    exact_mod_cast le
  · intro i
    refine ⟨by positivity,?_⟩
    intro h t aligned
    rw [div_mul_eq_mul_div,div_le_iff₀ qp,mul_comm _ (Fintype.card Q : ℝ)]
    exact_mod_cast (tile h t aligned).bound (f i)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
