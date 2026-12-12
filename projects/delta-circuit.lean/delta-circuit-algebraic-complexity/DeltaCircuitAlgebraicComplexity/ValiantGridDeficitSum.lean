import DeltaCircuitAlgebraicComplexity.ValiantGridBinaryRanks

/-! Independent cut choices are allowed for different terms. Their
normalized capacities must still pay for one common full-rank probe. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {I K : Type} [Field K] [Fintype I]
  {σ : Fin d → Bool} {y z : Format (Arena d) K}
  {c p a : ℝ} {h : Arena d → ℝ} {t : ℝ}

def Compatible (σ : Fin d → Bool) (h : Arena d → ℝ) (t : ℝ) : Prop :=
  Aligned σ h t ∨ Aligned (reverseChoice σ) h t

theorem ShareBound.compatible (b : ShareBound σ z y a) (al : Compatible σ h t) :
    a * levelRank h t y ≤ (levelRank h t z : ℝ) :=
  al.elim (b.2 h t) (b.reverse.2 h t)

def Deficit (σ : Fin d → Bool) (z y : Format (Arena d) K) (m : ℕ) : Prop :=
  ∃ h t, Compatible σ h t ∧ 2^m * levelRank h t z ≤ levelRank h t y

def bitFraction (m : ℕ) : ℝ := 1 / (2:ℝ)^m

theorem ShareBound.fraction {m : ℕ} (b : ShareBound σ z y a)
    (pos : BinaryRanks y) (loss : Deficit σ z y m) : a ≤ bitFraction m := by
  obtain ⟨h,t,al,le⟩ := loss
  have hz : (0:ℝ) < levelRank h t y := by exact_mod_cast pos.pos h t
  have frac : (levelRank h t z : ℝ) ≤ bitFraction m * levelRank h t y := by
    rw [bitFraction,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast le
  exact le_of_mul_le_mul_right ((b.compatible al).trans frac) hz

theorem Targets.cut_ratios {u : I → Format (Arena d) K} (a : Targets d K c y p)
    (f : FromFamily y u) (g : I → Arena d → ℝ) (r : I → ℝ)
    (ok : ∀ i, Compatible σ (g i) (r i)) :
    1 ≤ ∑ i, (levelRank (g i) (r i) (u i) : ℝ) / levelRank (g i) (r i) y := by
  obtain ⟨w,total,cap⟩ := a.allocate f σ
  refine total.trans (Finset.sum_le_sum fun i _ => ?_)
  have hz : (0:ℝ) < levelRank (g i) (r i) y := by
    exact_mod_cast a.binary.pos (g i) (r i)
  exact (le_div_iff₀ hz).mpr ((cap i).compatible (ok i))

theorem Targets.deficit_sum {u : I → Format (Arena d) K} (a : Targets d K c y p)
    (f : FromFamily y u) (m : I → ℕ) (loss : ∀ i, Deficit σ (u i) y (m i)) :
    1 ≤ ∑ i, bitFraction (m i) := by
  obtain ⟨w,total,cap⟩ := a.allocate f σ
  exact total.trans (Finset.sum_le_sum fun i _ => (cap i).fraction a.binary (loss i))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
