import DeltaCircuit.CircuitDAG
import DeltaCircuitInteractive.PCPSchedule

namespace DeltaCircuit.Interactive.PCP

namespace Schedule

variable {A : Type}

/-- Build the schedule backwards since the most recent reply comes first. -/
def fixed : List A → Schedule A
  | [] => .start
  | i :: is => (fixed is).ask (fun _ => i)

theorem fixed_cost (is : List A) : (fixed is).cost = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih => exact congrArg Nat.succ ih

theorem fixed_answers (is : List A) (w : A → Bool) :
    (fixed is).answers w = is.map w := by
  induction is with
  | nil => rfl
  | cons i is ih => exact congrArg (List.cons (w i)) ih

end Schedule

namespace CircuitSAT

variable {σ : GateSpecification Bool Bool}

/-- A test contains only its ordered addresses and a predicate on their replies. -/
structure Test where
  wires : List ℕ
  read : List Bool → Bool
  small : wires.length ≤ 3

def Test.run (T : Test) (w : ℕ → Bool) : Bool := T.read (T.wires.map w)

def outputTest (i : ℕ) : Test := ⟨[i], fun bits => bits.headD false, by simp⟩

def gateTest (i : ℕ) (g : Node Bool Bool σ) (h : g.sources.length ≤ 2) : Test where
  wires := i :: g.sources
  read bits := bits.headD false ==
    g.gate.evaluate (fun j => (bits.tail[j.val]?).getD false)
  small := Nat.succ_le_succ h

theorem gateTest_iff (i : ℕ) (g : Node Bool Bool σ) (h : g.sources.length ≤ 2)
    (w : ℕ → Bool) : (gateTest i g h).run w = true ↔ w i = g.evaluate w := by
  have eq : (fun j : Fin g.gate.arity => ((g.sources.map w)[j.val]?).getD false) =
      (fun j => w (g.sources.get (Fin.cast g.sources_length.symm j))) := by
    funext j
    have hj : j.val < g.sources.length := g.sources_length.symm ▸ j.isLt
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
    rfl
  change (w i == g.gate.evaluate (fun j => ((g.sources.map w)[j.val]?).getD false)) = true ↔ _
  rw [eq, beq_iff_eq]
  rfl

def strategy {X R : Type} (tests : X → R → Test) : Strategy X ℕ R 3 where
  plan x r := Schedule.fixed (tests x r).wires
  read x r := (tests x r).read
  bound x r := by rw [Schedule.fixed_cost]; exact (tests x r).small

theorem strategy_accept {X R : Type} (tests : X → R → Test) (x : X) (r : R) (w : ℕ → Bool) :
    (strategy tests).verifier.accept x r w = (tests x r).run w := by
  simp only [Strategy.verifier, strategy, Schedule.fixed_answers, Test.run]

end CircuitSAT

end DeltaCircuit.Interactive.PCP
