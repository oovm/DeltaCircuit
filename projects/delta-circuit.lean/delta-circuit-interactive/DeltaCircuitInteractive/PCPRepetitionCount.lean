import DeltaCircuitInteractive.PCPRepetition
import Mathlib.Data.Fintype.Pi

namespace DeltaCircuit.Interactive.PCP

variable {X A R : Type} {q : ℕ}

abbrev Verifier.Passing (V : Verifier X A R q) (x : X) (w : A → Bool) :=
  {r : R // V.accept x r w = true}

theorem Verifier.passing_card [Fintype R] (V : Verifier X A R q) (x : X) (w : A → Bool) :
    Fintype.card (V.Passing x w) = V.accepted x w := by
  unfold Passing accepted
  rw [Fintype.card_subtype, ← Finset.sum_filter]
  simp

namespace Strategy

variable (P : Strategy X A R q)

/-- The proof is outside the tuple. No independence hypothesis on the
addresses read by different runs is needed. -/
def passingTuple (t : ℕ) (x : X) (w : A → Bool) :
    (P.amplify t).verifier.Passing x w ≃ (Fin t → P.verifier.Passing x w) where
  toFun rs i := ⟨rs.val i, (P.amplify_accept t x rs.val w).mp rs.property i⟩
  invFun rs := ⟨fun i => (rs i).val,
    (P.amplify_accept t x _ w).mpr fun i => (rs i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype R]

theorem amplify_accepted (t : ℕ) (x : X) (w : A → Bool) :
    (P.amplify t).verifier.accepted x w = (P.verifier.accepted x w)^t := by
  rw [← Verifier.passing_card, Fintype.card_congr (P.passingTuple t x w),
    Fintype.card_fun, Fintype.card_fin, Verifier.passing_card]

theorem tuple_card (t : ℕ) : Fintype.card (Fin t → R) = (Fintype.card R)^t := by
  rw [Fintype.card_fun, Fintype.card_fin]

theorem random_bit_count (b t : ℕ) (bits : Fintype.card R = 2^b) :
    Fintype.card (Fin t → R) = 2^(b*t) := by
  rw [tuple_card, bits, pow_mul]

end Strategy

end DeltaCircuit.Interactive.PCP
