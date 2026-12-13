import DeltaCircuitAlgebraicComplexity.ValiantGridWordQuotient

/-! A single word reader works before the decomposition is chosen. Charge
r selector bits and retain only the n unfixed letters in the dimension bound. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k n r : ℕ} {K A J : Type} [Field K] [Fintype A] [Fintype J]
  {e : Fin d} {z w : Format (Arena d) K}
  {x : Tensor (Arena d) A K} {f : Fin k → Tensor (Arena d) A K}
  {p q B : ℝ}

def WordBudget (y : Format (Arena d) K) (e : Fin d) (k n r : ℕ) (p B : ℝ) : Prop :=
  let := y.finite
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (read : y.alphabet → I)
    (F : I → Arena d → y.alphabet → y.alphabet),
    Fintype.card I = 2^r ∧ WordOrbit e y I read F ∧
    ∀ g : Fin k → Tensor (Arena d) y.alphabet K, (∑ i, g i) = y.data →
      Essential B g → (∀ i, Within 1 p (g i)) →
      ∀ z : Fin k → Format (Arena d) K, (∀ i, Locally (z i) (box (g i))) →
      ∀ s b, let hit := fun a => decide (read a = b)
             MatchedIndependent e hit (fun i => livePart y.data (g i)) s true ∧
             k + 2^n * Module.finrank K (liveMismatch y.data g e hit s true) ≤
               2^n * ∑ i, levelRank (atLeg (tipAt e s)) 1 (z i)

theorem power_word_budget (K : Type) [Field K] (n r k : ℕ) (e : Fin d)
    (bit : Single 1 (allBit d K) q) (le : p ≤ B) (pay : q^r*p ≤ B) :
    WordBudget (copies (fullBlock d K) (n+r)) e k n r p B := by
  let y := copies (fullBlock d K) (n+r)
  let := y.finite
  obtain ⟨I,fi,di,read,F,card,orb,count⟩ := power_word_orbit K e n r
  refine ⟨I,fi,di,read,F,card,orb,?_⟩
  intro g sum ess w z loc s b
  have h := (ess.livePart sum w le).word_independent (fun i => (w i).livePart y.data)
    bit pay (livePart_total sum) read F orb card.le s b
  obtain ⟨Q,fq,v,sz,_⟩ := word_power K d (n+r)
  have nonempty : Nonempty Q := Fintype.card_pos_iff.mp (by rw [sz]; positivity)
  let : Nonempty y.alphabet := nonempty.map (v (tipAt e s))
  refine ⟨h,live_row_budget h ?_ z loc⟩
  simp only [decide_eq_true_eq]
  exact count s b

theorem word_payment {γ η : ℝ} (hq : 0 < q) :
    q^r * Real.exp ((2*d-γ)*n) ≤ Real.exp ((2*d-η)*n) ↔
    r * Real.log q ≤ (γ-η)*n := by
  conv_lhs => lhs; lhs; rw [← Real.exp_log hq]
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  constructor <;> intro h <;> linarith only [h]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
