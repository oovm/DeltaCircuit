import DeltaCircuitAlgebraicComplexity.ValiantGridJointKernel

/-! Erase a block by one kernel on the joint row space, keeping a common
residual target and the previous bounds on every admissible later cut. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K A I : Type} [Field K] [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
  {s b : Finset (Fin d)} {P : (Arena d → ℝ) → ℝ → Prop}
  {z : I → Format (Arena d) K} {t : Finset I}

omit [Fintype I] in
theorem JointSum.remove (src : JointSum A z s t P) (sub : b ⊆ s) (σ : Fin d → Bool)
    (g : Finset I) (inc : g ⊆ t) (h : I → Arena d → ℝ) (u : I → ℝ)
    (ok : ∀ a ∈ g, P (h a) (u a) ∧ isolatesBlock s b σ (h a) (u a))
    (low : (∑ a ∈ g, levelRank (h a) (u a) (z a)) < (Fintype.card A)^b.card) :
    JointSum A z (s \ b) (t \ g) (fun H r => P H r ∧ JointSide b σ H r) := by
  obtain ⟨f,sum,cap⟩ := src
  have lt := lt_of_le_of_lt ((joint_total b σ f g).trans
    (Finset.sum_le_sum fun a ha =>
      (cap a (inc ha) _ _ (ok a ha).1).block (ok a ha).2)) low
  obtain ⟨v,x,one,zero⟩ := joint_kernel lt
  refine ⟨fun a => contractBlock b σ v x (f a),?_,?_⟩
  · rw [← contract_target sub σ v x one,← sum,contract_sum,← Finset.sum_sdiff inc]
    rw [contract_sum] at zero
    rw [zero,add_zero]
  · intro a ha H r allow
    exact (cap a (Finset.mem_sdiff.mp ha).1 H r allow.1).contract allow.2 v x

def blockPass (s b : Finset (Fin d)) (σ : Fin d → Bool) (P : (Arena d → ℝ) → ℝ → Prop)
    (q k : ℕ) (y : Format (Arena d) K) : Prop :=
  ∀ h u, P h u → isolatesBlock s b σ h u → q^b.card ≤ k * levelRank h u y

theorem JointSum.retain (src : JointSum A z s t P) (sub : b ⊆ s) (σ : Fin d → Bool) :
    ∃ t' ⊆ t, JointSum A z (s \ b) t' (fun h u => P h u ∧ JointSide b σ h u) ∧
      ∀ a ∈ t', blockPass s b σ P (Fintype.card A) (Fintype.card I) (z a) := by
  classical
  let g := t.filter (fun a => ¬blockPass s b σ P (Fintype.card A) (Fintype.card I) (z a))
  have bad (a) (ha : a ∈ g) : ∃ h u, (P h u ∧ isolatesBlock s b σ h u) ∧
      Fintype.card I * levelRank h u (z a) < (Fintype.card A)^b.card := by
    have fail := (Finset.mem_filter.mp ha).2
    unfold blockPass at fail
    push Not at fail
    simpa only [and_assoc] using fail
  choose! h u ok small using bad
  refine ⟨t \ g,Finset.sdiff_subset,src.remove sub σ g (Finset.filter_subset _ _) h u ok
    (small_total _ _ (pow_pos Fintype.card_pos _) small),?_⟩
  intro a ha
  obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp ha
  exact of_not_not fun ne => out (Finset.mem_filter.mpr ⟨mem,ne⟩)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
