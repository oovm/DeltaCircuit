import DeltaCircuitInteractive.PCPNineView

namespace DeltaCircuit.Interactive.PCP.ThreeCNF

open Hadamard Hadamard.Alphabet BLR Finset

variable {A R : Type} {k : ℕ}

structure Lit (A : Type) where
  addr : A
  want : Bool

structure Triple (A : Type) where
  first : Lit A
  second : Lit A
  third : Lit A

def Triple.holds (c : Triple A) (w : A → Bool) : Bool :=
  (w c.first.addr == c.first.want) || (w c.second.addr == c.second.want) ||
    (w c.third.addr == c.third.want)

def unitClause (i : A) (b : Bool) : Triple A := ⟨⟨i,b⟩, ⟨i,b⟩, ⟨i,b⟩⟩

theorem unit_holds (i : A) (b : Bool) (w : A → Bool) :
    (unitClause i b).holds w = (w i == b) := by
  simp [Triple.holds, unitClause]

abbrev Formula (A R : Type) := R → Triple A

def unsatCount [Fintype R] (F : Formula A R) (w : A → Bool) :=
  weight fun r => !(F r).holds w

/-- Occurrences, not distinct addresses, are charged. -/
def inspect (A R : Type) : Strategy (Formula A R) A R 3 where
  plan F r := Schedule.fixed [(F r).first.addr, (F r).second.addr, (F r).third.addr]
  read F r bits := match bits with
    | [a,b,c] => (a == (F r).first.want) || (b == (F r).second.want) ||
        (c == (F r).third.want)
    | _ => false
  bound _ _ := le_rfl

theorem queries (F : Formula A R) (r : R) : ((inspect A R).plan F r).cost = 3 := rfl

theorem inspect_accept (F : Formula A R) (r : R) (w : A → Bool) :
    (inspect A R).verifier.accept F r w = (F r).holds w := by
  simp only [Strategy.verifier, inspect, Schedule.fixed_answers]
  rfl

theorem inspect_rejected [Fintype R] (F : Formula A R) (w : A → Bool) :
    (inspect A R).verifier.rejected F w = unsatCount F w := by
  rw [Verifier.rejected, unsatCount, weight]
  refine sum_congr rfl fun r _ => ?_
  rw [inspect_accept]
  cases (F r).holds w <;> rfl

end DeltaCircuit.Interactive.PCP.ThreeCNF
