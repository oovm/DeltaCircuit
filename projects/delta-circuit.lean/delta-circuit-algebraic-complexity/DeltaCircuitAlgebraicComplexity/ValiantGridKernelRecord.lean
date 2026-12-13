import DeltaCircuitAlgebraicComplexity.ValiantGridAdaptiveKernel

/-! Record the failed occurrences and their actual cut certificates. The
same normalized kernel updates the price on every subsequent cut. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {A I K : Type} [Field K] [Fintype A] [Nonempty A] [Fintype I]
  {s b : Finset (Fin d)} {t : Finset I} {z : I → Format (Arena d) K}
  {P : (Arena d → ℝ) → ℝ → ℕ}

def rankPass (s b : Finset (Fin d)) (σ : Fin d → Bool) (P : (Arena d → ℝ) → ℝ → ℕ)
    (q k : ℕ) (y : Format (Arena d) K) : Prop :=
  ∀ h u, isolatesBlock s b σ h u → q^b.card ≤ k * (P h u * levelRank h u y)

def KernelRecord (z : I → Format (Arena d) K) (s b : Finset (Fin d)) (σ : Fin d → Bool)
    (t g : Finset I) (P : (Arena d → ℝ) → ℝ → ℕ) (v : (b → A) → K) : Prop :=
  (∀ a, a ∈ g ↔ a ∈ t ∧ ¬rankPass s b σ P (Fintype.card A) (Fintype.card I) (z a)) ∧
  ∃ (h : I → Arena d → ℝ) (u : I → ℝ) (m : ℕ),
    (∀ a ∈ g, isolatesBlock s b σ (h a) (u a) ∧
      Fintype.card I * (P (h a) (u a) * levelRank (h a) (u a) (z a)) < (Fintype.card A)^b.card) ∧
    m ≤ ∑ a ∈ g, P (h a) (u a) * levelRank (h a) (u a) (z a) ∧ RankBudget b σ v m

theorem RankSum.record [DecidableEq I] (src : RankSum A z s t P)
    (sub : b ⊆ s) (σ : Fin d → Bool) :
    ∃ (g : Finset I) (v : (b → A) → K), KernelRecord z s b σ t g P v ∧
      RankSum A z (s \ b) (t \ g) (fun H r => kernelRank b σ v H r * P H r) := by
  classical
  let g := t.filter (fun a => ¬rankPass s b σ P (Fintype.card A) (Fintype.card I) (z a))
  have bad (a) (ha : a ∈ g) : ∃ h u, isolatesBlock s b σ h u ∧
      Fintype.card I * (P h u * levelRank h u (z a)) < (Fintype.card A)^b.card := by
    have fail := (Finset.mem_filter.mp ha).2
    unfold rankPass at fail
    push Not at fail
    exact fail
  choose! h u ok small using bad
  have low := small_total g (fun a => P (h a) (u a) * levelRank (h a) (u a) (z a))
    (pow_pos Fintype.card_pos b.card) small
  obtain ⟨v,m,le,budget,next⟩ := src.cancel sub σ g (Finset.filter_subset _ _) h u ok low
  exact ⟨g,v,⟨fun _ => Finset.mem_filter,h,u,m,fun a ha => ⟨ok a ha,small a ha⟩,le,budget⟩,next⟩

omit [Nonempty A] in
theorem KernelRecord.no_loss {σ : Fin d → Bool} {v : (b → A) → K}
    (rec : KernelRecord z s b σ t ∅ P v) (h : Arena d → ℝ) (u : ℝ) :
    kernelRank b σ v h u ≤ 1 := by
  obtain ⟨_,_,_,m,_,le,budget⟩ := rec
  rw [Finset.sum_empty] at le
  exact ((budget.2.1 h u).trans (min_le_left _ _)).trans (Nat.add_le_add_right le 1)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
