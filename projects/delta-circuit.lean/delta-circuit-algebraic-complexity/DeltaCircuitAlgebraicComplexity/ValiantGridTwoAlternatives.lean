import DeltaCircuitAlgebraicComplexity.ValiantGridCrossedCuts

/-! Two independently decoded stocks can fail on different cuts only
when every such pair of cuts crosses in both relative orientations. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K : Type} [Field K] {y z w : Format (Arena d) K}
  {c p : ℝ} {h g : Arena d → ℝ} {t u : ℝ}

def TwoFrom (y z w : Format (Arena d) K) : Prop :=
  ∃ f g : Tensor (Arena d) y.alphabet K,
    f + g = y.data ∧ Locally z (rebox y f) ∧ Locally w (rebox y g)

theorem Targets.two_choices (a : Targets d K c y p) (b : TwoFrom y z w)
    (σ : Fin d → Bool) : Handles σ z y 2 ∨ Handles σ w y 2 := by
  obtain ⟨f,g,eq,fz,gw⟩ := b
  have sum : [f,g].sum = y.data := by simpa using eq
  obtain ⟨v,mem,hv⟩ := (a.oriented σ).select _ sum
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact Or.inl (hv.source fz)
  · exact Or.inr (hv.source gw)

theorem Targets.two_crossed (a : Targets d K c y p) (b : TwoFrom y z w)
    (l : 2 * levelRank h t z < levelRank h t y)
    (r : 2 * levelRank g u w < levelRank g u y) : Crossed h t g u := by
  apply crossed_of_incompatible
  intro σ al
  have right := (a.two_choices b σ).resolve_left (fun f => l.not_ge (f h t al))
  exact ⟨fun ar => r.not_ge (right g u ar),fun ar => r.not_ge (right.reverse g u ar)⟩

theorem Targets.two_disjoint (a : Targets d K c y p) (b : TwoFrom y z w)
    (sparse : ∀ i j a b, Faces h t i a → Faces g u i a →
      Faces h t j b → Faces g u j (!b) → i = j) :
    levelRank h t y ≤ 2 * levelRank h t z ∨ levelRank g u y ≤ 2 * levelRank g u w := by
  by_contra! bad
  obtain ⟨i,j,ne,a',b',hi,gi,hj,gj⟩ := a.two_crossed b bad.1 bad.2
  exact ne (sparse i j a' b' hi gi hj gj)

theorem Targets.two_sources (a : Targets d K c y p) {B : ℝ} (b : UnderCap c y B 2) :
    ∃ z w q r, Stock d K c z q ∧ q ≤ B ∧ Stock d K c w r ∧ r ≤ B ∧ TwoFrom y z w := by
  let := y.finite
  obtain ⟨l,len,sum,le,_⟩ := a.orientation_list b
  obtain ⟨f,g,eq⟩ := List.length_eq_two.mp len
  subst l
  obtain ⟨z,q,s,hq,m⟩ := le f (by simp)
  obtain ⟨w,r,s',hr,m'⟩ := le g (by simp)
  exact ⟨z,w,q,r,s,hq,s',hr,f,g,by simpa using sum,m,m'⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
