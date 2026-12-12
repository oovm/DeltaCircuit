import DeltaCircuitInteractive.PCPCloudLoss

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud

open Finset

variable {V R : Type} {d q : ℕ} [Fintype R] {E : Instance V R q}

variable [DecidableEq V]

def mass (E : Instance V R q) (v : V) (S : Port R → Bool) :=
  ∑ x, if owner E x = v then bit (S x) else 0

def small (E : Instance V R q) (S : Port R → Bool) : Prop :=
  ∀ v, mass E v S ≤ mass E v (fun x => !S x)

def votes (E : Instance V R q) (f : Port R → Fin q) (v : V) (j : Fin q) :=
  mass E v (fun x => f x == j)

def Plurality (E : Instance V R q) (f : Port R → Fin q) (g : V → Fin q) : Prop :=
  ∀ v j, votes E f v j ≤ votes E f v (g v)

theorem plurality_exists [NeZero q] (E : Instance V R q) (f : Port R → Fin q) :
    ∃ g, Plurality E f g := by
  have chooseOne (v : V) : ∃ i, ∀ j, votes E f v j ≤ votes E f v i := by
    obtain ⟨i, _, h⟩ := exists_max_image univ (votes E f v) univ_nonempty
    exact ⟨i, fun j => h j (mem_univ j)⟩
  exact Classical.axiomOfChoice chooseOne

/-- Only the occurrences changed by rounding belong to a minority set.
An arbitrary choice among tied maxima is enough. -/
def minority (E : Instance V R q) (f : Port R → Fin q) (g : V → Fin q)
    (j : Fin q) (x : Port R) : Bool :=
  if f x = j then !(f x == g (owner E x)) else false

theorem minority_small {f : Port R → Fin q} {g : V → Fin q}
    (win : Plurality E f g) (j : Fin q) : small E (minority E f g j) := by
  intro v
  refine le_trans ?_ ((win v j).trans ?_)
  · unfold votes mass
    refine sum_le_sum fun x _ => ?_
    by_cases h : owner E x = v
    · by_cases eq : f x = j <;> simp [minority, eq, bit, h]
      split <;> omega
    · simp [h]
  · unfold votes mass
    refine sum_le_sum fun x _ => ?_
    by_cases h : owner E x = v
    · by_cases eq : f x = g v <;> simp [minority, h, eq, bit]
    · simp [h]

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud
