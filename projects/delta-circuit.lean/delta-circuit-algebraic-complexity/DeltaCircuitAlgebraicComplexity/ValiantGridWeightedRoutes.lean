import DeltaCircuitAlgebraicComplexity.ValiantGridWeightedSeparation

/-! A crossed pair can carry two equally weighted coordinates on every cut.
Reversing either wire already pays for the entire pair in rectangle labels. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K : Type} [Field K] {c : ℝ} {z : Format (Arena d) K}

theorem labels_direct (K : Type) [Field K] (e : Fin d) (b : Bool)
    (h : Arena d → ℝ) (t : ℝ) {w n : ℕ} (le : w ≤ n) :
    2^w ≤ wireLabels e b h t ^ w * levelRank h t (demand K e) ^ n := by
  have low : 2 ≤ wireLabels e b h t * levelRank h t (demand K e) := by
    rw [demand_crossing K h t e b]
    by_cases l : h (tipAt e b) < t <;> by_cases r : h (tipAt e (!b)) < t <;>
      norm_num [wireLabels,crossing,l,r]
  have p := (Supply.target (c := 1) (K := K) e).binary.pos h t
  have bound := Nat.pow_le_pow_left low w
  rw [mul_pow] at bound
  exact bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p le))

theorem labels_cross {p : ℝ} (s : Stock d K c z p)
    (i j : Fin d) (σ : Fin d → Bool)
    (cap : ∀ τ, routeSide i j τ = routeSide i j σ → ∀ h t, Aligned τ h t →
      levelRank h t (demand K i) * levelRank h t (demand K j) ≤ levelRank h t z)
    (h : Arena d → ℝ) (t : ℝ) :
    2 * 2 ≤ (wireLabels i (σ i) h t * wireLabels j (σ j) h t) * levelRank h t z := by
  let L (e : Fin d) := wireLabels e (σ e) h t
  have pos (e) : 0 < L e := by unfold L wireLabels; split_ifs <;> decide
  have big (e) (lt : L e < 4) : h (tipAt e (!(σ e))) < t → h (tipAt e (σ e)) < t := by
    intro r
    by_contra l
    simp [L,wireLabels,l,r] at lt
  by_cases small : L i * L j < 4
  · let τ (e : Fin d) := if h (tipAt e (!(σ e))) < t → h (tipAt e (σ e)) < t
        then σ e else !(σ e)
    have al : Aligned τ h t := by
      intro e
      unfold τ
      split
      · assumption
      · rename_i bad
        push Not at bad
        exact fun _ => bad.1
    have ei : τ i = σ i := ite_eq_left (big i (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pos j)) small))
    have ej : τ j = σ j := ite_eq_left (big j (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (pos i)) small))
    have le := cap τ (by simp only [routeSide,ei,ej]) h t al
    have pair := Nat.mul_le_mul (labels_direct K i (σ i) h t (le_refl 1))
      (labels_direct K j (σ j) h t (le_refl 1))
    simp only [pow_one] at pair
    rw [mul_mul_mul_comm] at pair
    exact pair.trans (Nat.mul_le_mul_left _ le)
  · exact (le_of_not_gt small).trans (Nat.le_mul_of_pos_right _ (s.binary.pos h t))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
