import DeltaCircuitInteractive.PCPPortCheck
import DeltaCircuitInteractive.PCPQuadraticVerifier

namespace DeltaCircuit.Interactive.PCP.Hadamard

open BLR Finset
open scoped Classical

/-- Each port links a specified linear observation of the local witness
to a shared address. Distinct ports may ask for the same address. -/
structure Block (A : Type) (d n m k : ℕ) where
  sys : System d n m
  form : Fin k → Cube d
  addr : Fin k → A

namespace Block

variable {A : Type} {d n m k : ℕ} (B : Block A d n m k) (w : A → Bool)

def mistakes (g : Cube d → Bool) : ℕ :=
  weight fun i => g (B.form i) != w (B.addr i)

def Realizes (g : Cube d → Bool) : Prop :=
  Linear g ∧ B.sys.Valid g ∧ ∀ i, g (B.form i) = w (B.addr i)

private theorem candidates :
    ∃ j, j = k ∨ ∃ g, Linear g ∧ B.sys.Valid g ∧ B.mistakes w g = j :=
  ⟨k, Or.inl rfl⟩

/-- Distance in port occurrences, capped at k for an empty accepting set. -/
noncomputable def loss := Nat.find (B.candidates w)

theorem loss_le : B.loss w ≤ k := Nat.find_min' (B.candidates w) (Or.inl rfl)

theorem loss_le_mistakes {g : Cube d → Bool} (lin : Linear g) (ok : B.sys.Valid g) :
    B.loss w ≤ B.mistakes w g :=
  Nat.find_min' (B.candidates w) (Or.inr ⟨g, lin, ok, rfl⟩)

theorem loss_spec : B.loss w = k ∨
    ∃ g, Linear g ∧ B.sys.Valid g ∧ B.mistakes w g = B.loss w :=
  Nat.find_spec (B.candidates w)

theorem loss_zero_iff (hk : 0 < k) : B.loss w = 0 ↔ ∃ g, B.Realizes w g := by
  have exact_match (g : Cube d → Bool) :
      B.mistakes w g = 0 ↔ ∀ i, g (B.form i) = w (B.addr i) := by
    simp [mistakes, weight, bit]
  constructor
  · intro zero
    rcases B.loss_spec w with h | ⟨g, lin, ok, cost⟩
    · omega
    · exact ⟨g, lin, ok, (exact_match g).mp (cost.trans zero)⟩
  · rintro ⟨g, lin, ok, agree⟩
    exact Nat.eq_zero_of_le_zero ((B.loss_le_mistakes w lin ok).trans_eq
      ((exact_match g).mpr agree))

def failures (f : Cube d → Bool) : ℕ :=
  ∑ i, portReject B.sys.trial f (B.form i) (w (B.addr i))

theorem distance_bound (f : Cube d → Bool) :
    B.loss w * Fintype.card (System.Tapes d n m) ≤ 24 * B.failures w f := by
  obtain ⟨g, lin, close⟩ := soundness f
  unfold failures
  rw [mul_sum]
  by_cases ok : B.sys.Valid g
  · refine (Nat.mul_le_mul_right _ (B.loss_le_mistakes w lin ok)).trans ?_
    rw [mistakes, weight, sum_mul]
    refine sum_le_sum fun i _ => ?_
    by_cases eq : g (B.form i) = w (B.addr i)
    · simp [eq, bit]
    · simp only [bit, bne_iff_ne.mpr eq, ite_true, one_mul]
      exact (port_sound B.sys.trial f _ _ lin close eq).trans
        (Nat.mul_le_mul_right _ (by decide : 3 ≤ 24))
  · refine (Nat.mul_le_mul_right _ (B.loss_le w)).trans ?_
    have tapes : k * Fintype.card (System.Tapes d n m) =
        ∑ _ : Fin k, Fintype.card (System.Tapes d n m) := by simp
    rw [tapes]
    refine sum_le_sum fun i _ => ?_
    exact (seven_sound_at B.sys.trial f lin close (B.sys.invalid_gap g lin ok)).trans
      (Nat.mul_le_mul_left 24 (seven_le_port _ _ _ _))

end Block

end DeltaCircuit.Interactive.PCP.Hadamard
