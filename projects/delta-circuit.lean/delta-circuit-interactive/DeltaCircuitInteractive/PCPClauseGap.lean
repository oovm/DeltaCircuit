import DeltaCircuitInteractive.PCPClauseScore
import DeltaCircuitInteractive.PCPConstraintGap

namespace DeltaCircuit.Interactive.PCP.ThreeCNF

open Hadamard Hadamard.Alphabet BLR Finset

variable {A R : Type} {k : ℕ}

def factor (k : ℕ) := 2^k * (k+2)

theorem row_count (R : Type) [Fintype R] (k : ℕ) :
    Fintype.card (Row R k) = Fintype.card R * factor k := by
  simp only [Row, Slot, Cube, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_fun, factor, Nat.add_comm 2 k]

theorem variable_count (A R : Type) [Fintype A] [Fintype R] (k : ℕ) :
    Fintype.card (Var A R k) = Fintype.card A + Fintype.card R * (2^k * (k+1)) := by
  simp only [Var, Cube, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_fun]

variable [Fintype R] (F : R → View A k)

theorem perfect_iff :
    (∃ v, ∀ z, (compile F z).holds v = true) ↔ ∃ w, ∀ r, View.accepts F w r = true := by
  constructor
  · rintro ⟨v,hv⟩
    have zero : unsatCount (compile F) v = 0 := (weight_not_zero_iff _).mpr hv
    have h := (project F v).trans_eq zero
    exact ⟨original v, (weight_not_zero_iff _).mp (Nat.eq_zero_of_le_zero h)⟩
  · rintro ⟨w,hw⟩
    have zero : rejected F w = 0 := (weight_not_zero_iff _).mpr hw
    exact ⟨extend F w, (weight_not_zero_iff _).mp ((extension_score F w).trans zero)⟩

theorem gap {a b : ℕ} (far : ∀ w, a * Fintype.card R ≤ b * rejected F w)
    (v : Var A R k → Bool) :
    a * Fintype.card (Row R k) ≤ b * factor k * unsatCount (compile F) v := by
  rw [row_count, ← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ ((far (original v)).trans
    (Nat.mul_le_mul_left _ (project F v)))).trans_eq (Nat.mul_right_comm _ _ _)

theorem nine_gap {V : Type} {q : ℕ} [NeZero q] (E : Instance V R q)
    {a b : ℕ} (far : Far E a b) (v : Var (Address V R q) (Tapes R q) 9 → Bool) :
    a * Fintype.card (Row (Tapes R q) 9) ≤
      1081344 * b * (inspect _ _).verifier.rejected (compile (views E)) v := by
  rw [inspect_rejected, show 1081344 * b = (192*b) * factor 9 by unfold factor; ring]
  apply gap
  intro w
  rw [rejected, views_rejected]
  exact reject E far w

theorem nine_complete {V : Type} {q : ℕ} (E : Instance V R q) (sat : Sat E) :
    ∃ v, ∀ z, (inspect _ _).verifier.accept (compile (views E)) z v = true := by
  obtain ⟨p,ok⟩ := Composition.perfect (blocks E) (fits E sat)
  simp only [inspect_accept]
  apply (perfect_iff _).mpr
  exact ⟨p, fun s => (views_accept E p s).trans (ok s)⟩

end DeltaCircuit.Interactive.PCP.ThreeCNF
