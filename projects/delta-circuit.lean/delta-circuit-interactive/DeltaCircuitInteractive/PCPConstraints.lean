import DeltaCircuitInteractive.PCPLocality

namespace DeltaCircuit.Interactive.PCP

open Finset

variable {A X R : Type} {q k : ℕ}

/-- A clause can inspect only values at its listed addresses. -/
structure Constraint (A : Type) (k : ℕ) where
  scope : Finset A
  width : scope.card ≤ k
  check : (↥scope → Bool) → Bool

def Constraint.holds (C : Constraint A k) (w : A → Bool) : Bool :=
  C.check (fun i => w i.val)

/-- Keep one clause per tape, including repetitions. -/
abbrev Instance (A R : Type) (k : ℕ) := R → Constraint A k

def score [Fintype R] (I : Instance A R k) (w : A → Bool) : ℕ :=
  ∑ r, if (I r).holds w then 1 else 0

namespace Verifier

variable (V : Verifier X A R q)

/-- Construct a local predicate by extending its argument arbitrarily off
the scope. Locality makes the particular default irrelevant. -/
theorem clause_exists (x : X) (r : R) :
    ∃ C : Constraint A (2^q - 1), ∀ w, C.holds w = V.accept x r w := by
  classical
  obtain ⟨S, small, agree⟩ := V.locality x r
  refine ⟨⟨S, small, fun bits => V.accept x r (fun i => if hi : i ∈ S then bits ⟨i, hi⟩ else false)⟩, ?_⟩
  intro w
  change V.accept x r (fun i => if _ : i ∈ S then w i else false) = _
  apply agree
  intro i hi
  simp [hi]

noncomputable def constraints (x : X) : Instance A R (2^q - 1) :=
  fun r => (V.clause_exists x r).choose

theorem constraints_exact (x : X) (r : R) (w : A → Bool) :
    (V.constraints x r).holds w = V.accept x r w :=
  (V.clause_exists x r).choose_spec w

variable [Fintype R]

theorem score_eq (x : X) (w : A → Bool) :
    score (V.constraints x) w = V.accepted x w := by
  unfold score accepted
  simp only [constraints_exact]

/-- A gap in acceptance is a gap for one shared assignment to the clauses. -/
theorem gap_iff (yes no : X → Prop) (c s : ℕ) :
    (V.Complete yes c ∧ V.Sound no s) ↔
      (∀ x, yes x → ∃ w, c ≤ score (V.constraints x) w) ∧
      (∀ x, no x → ∀ w, score (V.constraints x) w ≤ s) := by
  simp only [score_eq, Complete, Sound]

end Verifier

end DeltaCircuit.Interactive.PCP
