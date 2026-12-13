import DeltaCircuitAlgebraicComplexity.ValiantGridPowerEnvelope

/-! A discounted redemption shifts the background power down by one.
The boundary at power zero costs a constant depending only on the derivation. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Pricing
variable {d : ℕ} {K : Type} [Field K] {c r p : ℝ}
  {x y : Format (Arena d) K} {S : Seed (Arena d) K}

inductive Trade (c : ℝ) (x : Format (Arena d) K) (p : ℝ) :
    Rule (Format (Arena d) K) → Prop where
  | purchase {q} (h : Purchases d K c q) : Trade c x p q
  | redeem (hp : 0 < p) (z : Format (Arena d) K) :
    Trade c x p (.scale (z.pair x) z p⁻¹ (inv_pos.mpr hp))

def trades (c : ℝ) (x : Format (Arena d) K) (p : ℝ) := {q | Trade c x p q}

theorem trades_extend : Extends (trades c x p) :=
  fun _ h => Trade.purchase (Purchases.base h)

theorem redemption_estimate (hp : 0 < p)
    (upper : ∀ ⦃a k⦄, Supply d K c a k → 0 < k → ∀ z, S.raw z a ≤ k * S.val z)
    (der : Derives (trades c x p) y r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (B : ℝ), PrefixCap S x p n B →
      S.raw (copies x n) y ≤ (r * B + C) * p^n := by
  have pos (n : ℕ) (B : ℝ) (cap : PrefixCap S x p n B) : 0 ≤ B := by
    have le := cap 0 (Nat.zero_le _)
    rw [copies,S.unit,pow_zero,mul_one] at le
    exact zero_le_one.trans le
  induction der with
  | @bound a b hb h =>
    refine ⟨0,le_rfl,fun n B cap => ?_⟩
    rw [add_zero,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (cap n le_rfl) hb)
    change Trade c x p (.bound a b hb) at h
    cases h with
    | purchase h =>
      cases h with
      | base h =>
        cases h with
        | unit => rw [one_mul,S.raw_unit]
        | zero => rw [zero_mul,S.raw_zero]
        | entries => exact S.raw_upper _ _
  | @scale a b k hk t h sub ih =>
    obtain ⟨C,hC,ih⟩ := ih
    change Trade c x p (.scale a b k hk) at h
    cases h with
    | purchase h =>
      refine ⟨k*C,mul_nonneg hk.le hC,fun n B cap => ?_⟩
      rw [mul_assoc k t B,← mul_add,mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_left (ih n B cap) hk.le)
      cases h with
      | base h =>
        cases h with
        | localMap f => rw [one_mul]; exact S.raw_mono _ f
      | buy s =>
        rw [S.raw_shift]
        exact upper s hk _
    | redeem =>
      refine ⟨p⁻¹*C + S.raw (copies x 0) b,
        add_nonneg (mul_nonneg (by positivity) hC) (S.nonneg _),?_⟩
      intro n B cap
      cases n with
      | zero =>
        rw [pow_zero,mul_one]
        have hB := pos 0 B cap
        have ht := sub.nonneg
        linarith only [mul_nonneg (inv_pos.mpr hp).le hC,
          mul_nonneg (mul_nonneg (inv_pos.mpr hp).le ht) hB]
      | succ n =>
        rw [raw_succ,pow_succ']
        have step := ih n B (fun i hi => cap i (hi.trans (Nat.le_succ _)))
        apply step.trans
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (pow_pos hp n).le
        have extra := mul_nonneg (S.nonneg ((copies x 0).pair b)) hp.le
        unfold Seed.raw
        rw [add_mul,add_mul,mul_right_comm _ B, mul_right_comm _ C, inv_mul_cancel₀ hp.ne',
          one_mul, mul_right_comm _ t,inv_mul_cancel₀ hp.ne',one_mul]
        linarith only [extra]
  | @add a b e t u h _ _ ih jh =>
    obtain ⟨C,hC,i⟩ := ih
    obtain ⟨D,hD,j⟩ := jh
    refine ⟨C+D,add_nonneg hC hD,fun n B cap => ?_⟩
    change Trade c x p (.add a b e) at h
    cases h with
    | purchase h =>
      cases h with
      | base h =>
        cases h with
        | sum a b =>
          exact (S.raw_add _ a b).trans
            ((add_le_add (i n B cap) (j n B cap)).trans_eq (by ring))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
