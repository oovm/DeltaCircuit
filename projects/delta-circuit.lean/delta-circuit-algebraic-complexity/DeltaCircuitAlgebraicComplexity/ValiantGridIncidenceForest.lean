import DeltaCircuitAlgebraicComplexity.ValiantGridParityBound

/-! A leaf in every nonempty edge set rules out the even-degree
obstruction. This yields rank bounds without a supplied orientation. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open scoped Classical
variable {d : ℕ} {I K : Type} [Fintype I] [Field K]
  {c p : ℝ} {y : Format (Arena d) K} {z : I → Format (Arena d) K}
  {g : I → Arena d → ℝ} {u : I → ℝ}

def incidenceDegree {E J : Type} (s : Finset E) (v : E → J) (j : J) : ℕ :=
  (s.filter fun e => v e = j).card

def LeafProperty (g : I → Arena d → ℝ) (u : I → ℝ) : Prop :=
  ∀ s : Finset (Incidence g u), s.Nonempty →
    (∃ i, incidenceDegree s (fun e => e.val.1) i = 1) ∨
    (∃ j, incidenceDegree s (fun e => e.val.2.1) j = 1)

theorem OddIncidence.core (h : OddIncidence g u) :
    ∃ s : Finset (Incidence g u), s.Nonempty ∧
      (s.filter fun e => e.val.2.2 = true).card % 2 = 1 ∧
      ∀ a ∈ s, 2 ≤ incidenceDegree s (fun e => e.val.1) a.val.1 ∧
        2 ≤ incidenceDegree s (fun e => e.val.2.1) a.val.2.1 := by
  obtain ⟨s,l,r,odd⟩ := h
  have ne : s.Nonempty := by
    by_contra! no
    simp [no] at odd
  refine ⟨s,ne,odd,?_⟩
  intro a ha
  have bound {J : Type} [Fintype J] (v : Incidence g u → J)
      (even : EvenFibers s v) : 2 ≤ incidenceDegree s v (v a) := by
    have pos : 0 < (s.filter fun e => v e = v a).card :=
      Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
    have eq := even (v a)
    unfold incidenceDegree
    omega
  exact ⟨bound _ l,bound _ r⟩

omit [Fintype I] in
theorem LeafProperty.no_odd (leaf : LeafProperty g u) : ¬OddIncidence g u := by
  rintro ⟨s,l,r,odd⟩
  have ne : s.Nonempty := by
    by_contra! no
    simp [no] at odd
  rcases leaf s ne with ⟨i,hi⟩ | ⟨i,hi⟩
  · have e := l i
    have eq : incidenceDegree s (fun e => e.val.1) i % 2 = 0 := e
    omega
  · have e := r i
    have eq : incidenceDegree s (fun e => e.val.2.1) i % 2 = 0 := e
    omega

theorem Targets.forest_ratios (a : Targets d K c y p) (f : FromFamily y z)
    (leaf : LeafProperty g u) :
    1 ≤ ∑ i, (levelRank (g i) (u i) (z i) : ℝ) / levelRank (g i) (u i) y :=
  le_of_not_gt fun small => leaf.no_odd (a.parity_ratios f small)

theorem Targets.forest_member (a : Targets d K c y p) (f : FromFamily y z)
    (leaf : LeafProperty g u) :
    ∃ i, levelRank (g i) (u i) y ≤ Fintype.card I * levelRank (g i) (u i) (z i) := by
  by_contra! bad
  exact leaf.no_odd (a.parity_shortfall f bad)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
