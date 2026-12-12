import DeltaCircuitAlgebraicComplexity.ValiantGridTwoAlternatives

/-! On cuts splitting at most one pair, orientation is immaterial.
An uncovered sum must contain two distinct terms passing all these tests. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Placement.Directions
variable {d k N : ℕ} {K : Type} [Field K] {y z : Format (Arena d) K}
  {σ : Fin d → Bool} {c B : ℝ} {h : Arena d → ℝ} {t : ℝ}

def Thin (h : Arena d → ℝ) (t : ℝ) : Prop :=
  ∀ i j a b, Faces h t i a → Faces h t j b → i = j

def PassesThin (z y : Format (Arena d) K) (k : ℕ) : Prop :=
  ∀ h t, Thin h t → levelRank h t y ≤ k * levelRank h t z

theorem thin_aligned (thin : Thin h t) (σ : Fin d → Bool) :
    Aligned σ h t ∨ Aligned (reverseChoice σ) h t := by
  by_cases a : ∀ e b, Faces h t e b → σ e = b
  · exact Or.inl (aligned_of_faces a)
  push Not at a
  obtain ⟨i,b,f,ne⟩ := a
  right
  apply aligned_of_faces
  intro j u g
  have e := thin i j b u f g
  subst j
  rw [← f.unique g]
  unfold reverseChoice
  cases eq : σ i <;> cases b <;> simp [eq] at ne ⊢

theorem Handles.thin (a : Handles σ z y k) : PassesThin z y k := by
  intro h t thin
  exact (thin_aligned thin σ).elim (a h t) (a.reverse h t)

theorem some_alignment (h : Arena d → ℝ) (t : ℝ) : ∃ σ, Aligned σ h t := by
  classical
  refine ⟨fun e => if Faces h t e true then true else false,aligned_of_faces ?_⟩
  intro e b f
  cases b
  · exact ite_eq_right (fun g => Bool.false_ne_true (f.unique g))
  · exact ite_eq_left f

theorem two_thin_members (l : List (Tensor (Arena d) y.alphabet K))
    (sel : ∀ σ, ∃ v ∈ l, Handles σ (rebox y v) y k)
    (miss : ∀ v ∈ l, ¬Covers (rebox y v) y k) :
    ∃ v ∈ l, ∃ w ∈ l, v ≠ w ∧ PassesThin (rebox y v) y k ∧ PassesThin (rebox y w) y k := by
  obtain ⟨v,hv,a⟩ := sel (fun _ => false)
  have bad := miss v hv
  unfold Covers at bad
  push Not at bad
  obtain ⟨x,t,small⟩ := bad
  obtain ⟨σ,aligned⟩ := some_alignment (height x) t
  obtain ⟨w,hw,b⟩ := sel σ
  refine ⟨v,hv,w,hw,?_,a.thin,b.thin⟩
  intro eq
  subst w
  exact small.not_ge (b _ _ aligned)

theorem Within.no_cover {N : ℕ} {v : Tensor (Arena d) y.alphabet K}
    (hy : y = copies (fullBlock d K) N)
    (a : @Within d y.alphabet K _ y.finite c B v)
    (miss : ¬Covered d K c N B k) : ¬Covers (rebox y v) y k := by
  subst y
  obtain ⟨z,p,s,le,m⟩ := a
  intro cov
  refine miss ⟨z,p,s,le,?_⟩
  intro x t
  let y := copies (fullBlock d K) N
  let := z.finite
  let := y.finite
  change Restricts z.data v at m
  have bound := Cut.monotone (Equiv.sumCompl fun i => height x i < t) m
  exact (cov x t).trans (Nat.mul_le_mul_left _ bound)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
