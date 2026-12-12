import DeltaCircuitInteractive.PCPQuadraticGap
import DeltaCircuitInteractive.PCPCircuitScore

namespace DeltaCircuit.Interactive.PCP.Hadamard.System

open BLR

variable {d n m : ℕ}

abbrev Tapes (d n m : ℕ) := Seed (Masks n m) d

def verifier (d n m : ℕ) : Strategy (System d n m) (Cube d) (Tapes d n m) 7 where
  plan S := (seven d (Masks n m)).plan S.trial
  read S := (seven d (Masks n m)).read S.trial
  bound S := (seven d (Masks n m)).bound S.trial

theorem tapes (d n m : ℕ) :
    Fintype.card (Tapes d n m) = 2^(m+n+n+d+d) := by
  simp only [Tapes, Seed, Masks, Cube, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, pow_add, mul_assoc]

theorem complete (d n m : ℕ) :
    (verifier d n m).verifier.Complete Sat (Fintype.card (Tapes d n m)) := by
  rintro S ⟨g, lin, valid⟩
  exact ⟨g, ((Verifier.accepted_all_iff _ _ _).mpr
    (seven_perfect S.trial g lin (S.valid_pass g lin valid))).ge⟩

theorem reject (S : System d n m) (unsat : ¬ S.Sat) (f : Cube d → Bool) :
    Fintype.card (Tapes d n m) ≤ 24 * (verifier d n m).verifier.rejected S f :=
  seven_sound S.trial f (fun g lin => S.invalid_gap g lin fun ok => unsat ⟨g,lin,ok⟩)

theorem sound (d n m : ℕ) :
    (verifier d n m).verifier.Sound (fun S => ¬ S.Sat)
      (23 * Fintype.card (Tapes d n m) / 24) := by
  intro S bad f
  have h := S.reject bad f
  have count := (verifier d n m).verifier.partition S f
  omega

end DeltaCircuit.Interactive.PCP.Hadamard.System
