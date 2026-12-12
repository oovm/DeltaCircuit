import DeltaCircuitAlgebraicComplexity.ValiantGridSummandList

/-! For a fixed orientation one actual summand works simultaneously
on all aligned cuts, even when the layouts and decoders vary by summand. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k : ℕ} {K : Type} [Field K] {y z : Format (Arena d) K}
  {σ : Fin d → Bool} {c B p : ℝ}

def Handles (σ : Fin d → Bool) (z y : Format (Arena d) K) (k : ℕ) : Prop :=
  ∀ h t, Aligned σ h t → levelRank h t y ≤ k * levelRank h t z

theorem Handles.source (a : Handles σ z y k) {u : Format (Arena d) K}
    (m : Locally u z) : Handles σ u y k := by
  let := u.finite
  let := z.finite
  change Restricts u.data z.data at m
  intro h t aligned
  have le := Cut.monotone (Equiv.sumCompl fun i => h i < t) m
  exact (a h t aligned).trans (Nat.mul_le_mul_left k le)

theorem Oriented.select (a : Oriented σ y)
    (l : List (Tensor (Arena d) y.alphabet K)) (sum : l.sum = y.data) :
    ∃ v ∈ l, Handles σ (rebox y v) y l.length := by
  obtain ⟨Q,fq,w,pos,full,tiled⟩ := a
  have eq : (sampled w l.sum).rank = Fintype.card Q := by rw [sum,full]
  obtain ⟨v,mem,large⟩ := sample_list_pick w l (pos.trans_eq eq.symm)
  rw [eq] at large
  refine ⟨v,mem,?_⟩
  intro h t aligned
  have b := (tiled h t aligned).bound v
  apply le_of_mul_le_mul_left _ pos
  calc
    _ ≤ (l.length * (sampled w v).rank) * levelRank h t y := Nat.mul_le_mul_right _ large
    _ = l.length * ((sampled w v).rank * levelRank h t y) := mul_assoc _ _ _
    _ ≤ l.length * (Fintype.card Q * levelRank h t (rebox y v)) := Nat.mul_le_mul_left _ b
    _ = _ := mul_left_comm _ _ _

theorem Targets.orientation_list (a : Targets d K c y p) (h : UnderCap c y B k) :
    letI := y.finite
    ∃ l : List (Tensor (Arena d) y.alphabet K), l.length = k ∧ l.sum = y.data ∧
      (∀ v ∈ l, Within c B v) ∧
      ∀ σ : Fin d → Bool, ∃ v ∈ l, Handles σ (rebox y v) y k := by
  let := y.finite
  obtain ⟨l,len,sum,le⟩ := Capped.list (A := y.alphabet) (f := y.data) h
  refine ⟨l,len,sum,le,?_⟩
  intro σ
  rw [← len]
  exact (a.oriented σ).select l sum

theorem Targets.orientation_stock (a : Targets d K c y p) (h : UnderCap c y B k)
    (σ : Fin d → Bool) : ∃ z r, Stock d K c z r ∧ r ≤ B ∧ Handles σ z y k := by
  let := y.finite
  obtain ⟨l,_,_,le,sel⟩ := a.orientation_list h
  obtain ⟨v,mem,hv⟩ := sel σ
  obtain ⟨z,r,s,b,m⟩ := le v mem
  exact ⟨z,r,s,b,hv.source m⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
