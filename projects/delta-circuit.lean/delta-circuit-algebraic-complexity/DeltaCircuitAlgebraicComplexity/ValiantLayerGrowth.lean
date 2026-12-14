import DeltaCircuitAlgebraicComplexity.ValiantLayerFilters
import DeltaCircuitAlgebraicComplexity.ValiantFullRankPositives

/-!
An arbitrarily small constant-factor saving in width is impossible even
with polynomially many independently filtered programs and polynomially
many errors. The hard lengths work for all programs and fields together.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.LayerProgram
open MvPolynomial Address LowDegree

theorem width_gap {u e : ℕ → ℕ} (hu : Bounded u) (he : Bounded e) (d N : ℕ) (hd : 0 < d) :
    ∃ n, N ≤ n ∧ ∀ r : ℕ, (d+1)*r ≤ d*(n+1) →
      u n * r^(n+1) + e n < (n+1)^(n+1) := by
  let b := d+N
  have hb : 0 < b := by unfold b; omega
  obtain ⟨n,hn,gap⟩ := successor_gap b hb (bounded_add hu he)
  refine ⟨n,by unfold b at hn; omega,?_⟩
  intro r h
  have small : r ≤ n+1 := by
    apply Nat.le_of_mul_le_mul_left _ hd
    exact (Nat.mul_le_mul_right _ (Nat.le_succ d)).trans h
  have lift : (b+1)*r ≤ b*(n+1) := by
    have aux := Nat.mul_le_mul_left N small
    unfold b
    rw [show d+N+1 = d+1+N by omega,Nat.add_mul,Nat.add_mul d N]
    exact Nat.add_le_add h aux
  let s := max 1 r
  have pos : 0 < s := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have cap : (b+1)*s ≤ b*(n+1) := by
    rcases max_choice 1 r with h₁|h₁
    · rw [show s = 1 from h₁,mul_one,mul_add,mul_one]
      have aux := Nat.mul_le_mul_left b (show 1 ≤ n by omega)
      omega
    · rwa [show s = r from h₁]
  suffices step : (u n * r^(n+1) + e n)*b^(n+1) < (n+1)^(n+1)*b^(n+1) from
    Nat.lt_of_mul_lt_mul_right step
  calc
    _ ≤ ((u n + e n)*s^(n+1))*b^(n+1) := by
      rw [Nat.add_mul (u n)]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right _ _) _))
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos pos)))
    _ = (u n + e n)*b^(n+1)*s^(n+1) := by ac_rfl
    _ < (b+1)^(n+1)*s^(n+1) := Nat.mul_lt_mul_of_pos_right gap (Nat.pow_pos pos)
    _ ≤ (n+1)^(n+1)*b^(n+1) := by
      rw [← mul_pow,← mul_pow,mul_comm (n+1)]
      exact Nat.pow_le_pow_left cap _

theorem robust_width {k w v e : ℕ → ℕ} (hk : Bounded k) (hw : Bounded w)
    (hv : Bounded v) (he : Bounded e) (d N : ℕ) (hd : 0 < d) :
    ∃ n, N ≤ n ∧ ∀ (K : Type) [Field K] (r j : ℕ), j ≤ k n →
      ∀ (p : Fin j → MvPolynomial (Vars n) K), (∀ i, Term r (p i)) →
      ∀ (T : Fin j → Check K n (w n)) (outer : Check K n (v n)) (q : MvPolynomial (Vars n) K),
        (∀ x y, table q x y = ∑ i, filtered (p i) (T i) x y) →
        (outer.errors q).card ≤ e n → d*(n+1) < (d+1)*r := by
  have len : Bounded (fun n => n+2) := ⟨2,1,fun n => by simp only [pow_one]; omega⟩
  have bound := bounded_mul (bounded_add (bounded_mul len hv) (constant 1))
    (bounded_mul hk (bounded_add (bounded_mul len hw) (constant 1)))
  obtain ⟨n,hn,gap⟩ := width_gap bound he d N hd
  refine ⟨n,hn,?_⟩
  intro K inst r j hj p h T outer q eq few
  by_contra! small
  have cap := filtered_errors p h T outer q eq
  rw [Fintype.card_fin] at cap
  apply (gap r small).not_ge
  apply cap.trans
  apply Nat.add_le_add _ few
  calc
    _ ≤ ((n+2)*v n+1) * (k n * (r^(n+1)*((n+2)*w n+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hj)
    _ = _ := by ac_rfl

/-- The same lower bound can hold for easy ordinary formulas. -/
theorem hard_formulas {k : ℕ → ℕ} (hk : Bounded k) (d N : ℕ) (hd : 0 < d) :
    ∃ n, N ≤ n ∧ ∀ (K : Type) [Field K], ∃ q : MvPolynomial (Vars n) K,
      Formula q (Rotation.fullBudget n) ∧
      (∀ z, wires z (slots n) 0 0 → q.coeff (Mixed.powers ((slots n).map (pick z))) = 1) ∧
      ∀ (r j : ℕ), j ≤ k n → ∀ p : Fin j → MvPolynomial (Vars n) K, (∀ i, Term r (p i)) →
        table q = table (∑ i, p i) → d*(n+1) < (d+1)*r := by
  obtain ⟨n,hn,gap⟩ := width_gap hk (constant 0) d N hd
  refine ⟨n,hn,?_⟩
  intro K inst
  obtain ⟨q,c,pos,rank,_⟩ := Rotation.full_rank_positives K n
  refine ⟨q,c,pos,?_⟩
  intro r j hj p h eq
  by_contra! small
  rw [eq] at rank
  have cap := sum_rank p h
  rw [rank,Fintype.card_fin] at cap
  exact (gap r small).not_ge (cap.trans (Nat.mul_le_mul_right _ hj))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.LayerProgram
