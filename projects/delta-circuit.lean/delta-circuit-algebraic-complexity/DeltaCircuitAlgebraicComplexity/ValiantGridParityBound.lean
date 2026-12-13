import DeltaCircuitAlgebraicComplexity.ValiantGridOddIncidence

/-! An impossible rank budget forces a signed obstruction even when
the cuts for different terms are chosen independently. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {I K : Type} [Fintype I] [Field K]
  {c p : ℝ} {y : Format (Arena d) K} {z : I → Format (Arena d) K}
  {g : I → Arena d → ℝ} {u : I → ℝ}

theorem Targets.parity_ratios (a : Targets d K c y p) (f : FromFamily y z)
    (small : (∑ i, (levelRank (g i) (u i) (z i) : ℝ) / levelRank (g i) (u i) y) < 1) :
    OddIncidence g u := by
  rw [odd_iff_incompatible]
  rintro ⟨σ,al⟩
  exact small.not_ge (a.cut_ratios f g u al)

theorem Targets.parity_losses (a : Targets d K c y p) (f : FromFamily y z)
    (m : I → ℕ) (low : ∀ i, 2^(m i) * levelRank (g i) (u i) (z i) ≤ levelRank (g i) (u i) y)
    (small : (∑ i, bitFraction (m i)) < 1) : OddIncidence g u := by
  rw [odd_iff_incompatible]
  rintro ⟨σ,al⟩
  exact small.not_ge (a.deficit_sum (σ := σ) f m fun i => ⟨g i,u i,al i,low i⟩)

theorem Targets.parity_shortfall (a : Targets d K c y p) (f : FromFamily y z)
    (low : ∀ i, Fintype.card I * levelRank (g i) (u i) (z i) < levelRank (g i) (u i) y) :
    OddIncidence g u := by
  rw [odd_iff_incompatible]
  rintro ⟨σ,al⟩
  obtain ⟨w,total,cap⟩ := a.allocate f σ
  by_cases ne : Nonempty I
  · have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
    have lt (i : I) : w i < 1 / (Fintype.card I : ℝ) := by
      have ht : (0:ℝ) < levelRank (g i) (u i) y := by exact_mod_cast a.binary.pos _ _
      apply lt_of_mul_lt_mul_right _ ht.le
      apply lt_of_le_of_lt ((cap i).compatible (al i))
      rw [div_mul_eq_mul_div,one_mul,lt_div_iff₀ hn,mul_comm]
      exact_mod_cast low i
    have sum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => lt i)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one_div,div_self hn.ne'] at sum
    exact sum.not_ge total
  · have : IsEmpty I := not_nonempty_iff.mp ne
    norm_num at total

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
