import DeltaCircuit.AdaptiveProbe
import DeltaCircuit.ExactResponse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Finite proof-oracle verifiers. Query cost is charged separately for
every random tape, with no access to the table except through queries. -/

namespace DeltaCircuit.Interactive.PCP

open Finset DeltaCircuit.Probe

variable {X A R : Type} {q : ℕ}

/-- The input and the random tape are public. The proof table is hidden. -/
structure Verifier (X A R : Type) (q : ℕ) where
  accept : X → R → (A → Bool) → Bool
  budget : ∀ x r, Computes (fun i (w : A → Bool) => w i) (accept x r) q

namespace Verifier

variable (V : Verifier X A R q)

def change (w dw : A → Bool) : A → Bool := fun i => w i != dw i

/-- Couple the two runs by using the same tape, input, and verifier. -/
def response (x : X) (r : R) (w dw : A → Bool) : Bool :=
  V.accept x r w != V.accept x r (change w dw)

theorem response_exact (x : X) (r : R) :
    ExactResponse change (fun b d => b != d) (V.accept x r) (V.response x r) := by
  intro w dw
  unfold response
  cases V.accept x r w <;> cases V.accept x r (change w dw) <;> rfl

variable [Fintype R]

def accepted (x : X) (w : A → Bool) : ℕ :=
  ∑ r, if V.accept x r w then 1 else 0

def rejected (x : X) (w : A → Bool) : ℕ :=
  ∑ r, if V.accept x r w then 0 else 1

theorem partition (x : X) (w : A → Bool) :
    V.accepted x w + V.rejected x w = Fintype.card R := by
  unfold accepted rejected
  rw [← sum_add_distrib]
  calc
    _ = ∑ _ : R, (1 : ℕ) := by
      refine sum_congr rfl fun r _ => ?_
      cases V.accept x r w <;> rfl
    _ = _ := by simp

/-- The witness quantifier is outside the sum over random tapes. -/
def Complete (yes : X → Prop) (c : ℕ) : Prop :=
  ∀ x, yes x → ∃ w, c ≤ V.accepted x w

def Sound (no : X → Prop) (s : ℕ) : Prop :=
  ∀ x, no x → ∀ w, V.accepted x w ≤ s

theorem disjoint {yes no : X → Prop} {c s : ℕ}
    (hc : V.Complete yes c) (hs : V.Sound no s) (gap : s < c) (x : X) :
    ¬ (yes x ∧ no x) := by
  rintro ⟨hy, hn⟩
  obtain ⟨w, hw⟩ := hc x hy
  exact gap.not_ge (hw.trans (hs x hn w))

def flips (x : X) (w dw : A → Bool) : ℕ :=
  ∑ r, if V.response x r w dw then 1 else 0

/-- Acceptance and a change in acceptance are distinct events. -/
theorem coupled_bound (x : X) (w dw : A → Bool) :
    V.accepted x w ≤ V.accepted x (change w dw) + V.flips x w dw := by
  unfold accepted flips response
  rw [← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  cases V.accept x r w <;> cases V.accept x r (change w dw) <;> decide

theorem coupled_reverse (x : X) (w dw : A → Bool) :
    V.accepted x (change w dw) ≤ V.accepted x w + V.flips x w dw := by
  unfold accepted flips response
  rw [← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  cases V.accept x r w <;> cases V.accept x r (change w dw) <;> decide

end Verifier

end DeltaCircuit.Interactive.PCP
