import DeltaCircuitAlgebraicComplexity.ValiantGridDeficitSum

/-! Losses certified on thin cuts persist in every orientation.
The selected term must cover the remaining fraction on every cut. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {I K : Type} [Field K] [Fintype I] [DecidableEq I]
  {y z : Format (Arena d) K} {c p : ℝ} {u : I → Format (Arena d) K}

def ThinLoss (z y : Format (Arena d) K) (m : ℕ) : Prop :=
  ∃ h t, Thin h t ∧ 2^m * levelRank h t z ≤ levelRank h t y

theorem ThinLoss.deficit {m : ℕ} (a : ThinLoss z y m) (σ : Fin d → Bool) :
    Deficit σ z y m := by
  obtain ⟨h,t,thin,le⟩ := a
  exact ⟨h,t,thin_aligned thin σ,le⟩

def restMass (m : I → ℕ) (i : I) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, bitFraction (m j)

theorem Targets.residual (a : Targets d K c y p) (f : FromFamily y u)
    (i : I) (m : I → ℕ) (loss : ∀ j, j ≠ i → ThinLoss (u j) y (m j))
    (h : Arena d → ℝ) (t : ℝ) :
    (1 - restMass m i) * levelRank h t y ≤ (levelRank h t (u i) : ℝ) := by
  obtain ⟨σ,al⟩ := some_alignment h t
  obtain ⟨w,total,b⟩ := a.allocate f σ
  have other : ∑ j ∈ Finset.univ.erase i, w j ≤ restMass m i :=
    Finset.sum_le_sum fun j hj =>
      (b j).fraction a.binary ((loss j (Finset.mem_erase.mp hj).1).deficit σ)
  have le : 1 - restMass m i ≤ w i := by
    rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)] at total
    linarith
  exact (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)).trans ((b i).2 h t al)

theorem Targets.residual_cover (a : Targets d K c y p) (f : FromFamily y u)
    (i : I) (m : I → ℕ) (loss : ∀ j, j ≠ i → ThinLoss (u j) y (m j))
    (bin : BinaryRanks (u i)) (n : ℕ) (small : restMass m i < 1 - bitFraction (n+1)) :
    ∀ h t, levelRank h t y ≤ 2^n * levelRank h t (u i) := by
  intro h t
  by_contra! cheap
  have le := a.binary.round bin cheap
  have bound : (levelRank h t (u i) : ℝ) ≤ bitFraction (n+1) * levelRank h t y := by
    rw [bitFraction,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast le
  have lt : bitFraction (n+1) < 1 - restMass m i := by linarith
  have pos : (0:ℝ) < levelRank h t y := by exact_mod_cast a.binary.pos h t
  exact (mul_lt_mul_of_pos_right lt pos).not_ge ((a.residual f i m loss h t).trans bound)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
