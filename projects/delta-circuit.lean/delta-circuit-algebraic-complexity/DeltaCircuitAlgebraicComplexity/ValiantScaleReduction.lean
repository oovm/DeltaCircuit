import DeltaCircuitAlgebraicComplexity.ValiantGroupScale

/-! A polynomial budget on the universal family allows at most linear
depth in the state width. The coefficient depends only on the degree;
the leading constant is absorbed by choosing the width sufficiently large. -/

namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Scale

theorem size_le {A k m L u : ℕ} (hu : threshold A k m L ≤ u) :
    A * (sizeIndex (List.range m) (Fin (states u)) + 1)^k ≤ 2^exponent k u := by
  have wide : u ≤ states u := Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le
  unfold threshold at hu
  have ha : A ≤ states u := by omega
  have hm : 7*m+1 ≤ states u := by omega
  have hc : sizeIndex (List.range m) (Fin (states u)) + 1 ≤ states u ^ 3 := by
    rw [sizeIndex, List.length_range, Fintype.card_fin]
    have pos : 1 ≤ states u ^ 2 := Nat.one_le_iff_ne_zero.mpr (by unfold states; positivity)
    calc
      _ ≤ m * (states u * (states u * 7)) + states u ^ 2 := Nat.add_le_add_left pos _
      _ = (7*m+1)*states u ^ 2 := by ring
      _ ≤ states u * states u ^ 2 := Nat.mul_le_mul_right _ hm
      _ = _ := by ring
  refine (Nat.mul_le_mul ha (Nat.pow_le_pow_left hc k)).trans ?_
  rw [← pow_mul, ← pow_succ', states, ← pow_mul, exponent, Nat.mul_comm (width u)]

theorem depth_le (k u : ℕ) :
    4 * exponent k u + 1 ≤ (12*k+5)*width u := by
  have pos : 0 < width u := by unfold width; positivity
  unfold exponent
  rw [← Nat.mul_assoc, show 4*(3*k+1) = 12*k+4 by omega,
    Nat.add_mul (12*k) 4, Nat.add_mul (12*k) 5]
  omega

/-- The analytic part of the separation may choose the chain length
after the polynomial degree, and the loss precision after the length.
It suffices to obstruct arbitrarily large widths for those choices. -/
theorem separation (K : Type) [Field K]
    (hard : ∀ k : ℕ, ∃ m L : ℕ, 0 < m ∧ 0 < L ∧ ∀ floor : ℕ,
      ∃ (u : ℕ) (a b : Fin (states u)), floor ≤ u ∧
        ¬ Representable K (List.range m) a b ((12*k+5)*width u) (2^(width u / L))) :
    VF K ⊂ VBP K := by
  apply separation_of_obstruction K
  intro A k
  obtain ⟨m, L, pos, hl, bad⟩ := hard k
  obtain ⟨u, a, b, hu, no⟩ := bad (threshold A k m L)
  refine ⟨m, states u, exponent k u, a, b, pos, size_le hu, ?_⟩
  rintro ⟨gs, count, ok, eq⟩
  apply no
  have loss' : loss m u ≤ width u / L := by
    apply (Nat.le_div_iff_mul_le hl).mpr
    rw [Nat.mul_comm]
    exact loss_le hu
  refine ⟨gs, count.trans ((groups_le hu).trans (Nat.pow_le_pow_right (by decide) loss')),
    ?_, eq⟩
  intro g hg
  obtain ⟨ord, dep, cost⟩ := ok g hg
  exact ⟨ord, dep.trans (depth_le k u), cost.trans (Nat.mul_le_mul_right _ (depth_le k u))⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Scale
