import DeltaCircuitInteractive.PCPCompositionGap

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet

open BLR

variable {h : ℕ}

/-- A linear functional must select exactly one coordinate. Off-diagonal
products vanish; the two linear checks require odd weight and legality. -/
def selector (legal : Cube h) : System h h 2 where
  variableAt := unitMask
  productAt i j := if i = j then unitMask i else fun _ => false
  row i := if i = 0 then fun _ => true else legal
  rhs _ := true

theorem selector_valid (legal : Cube h) (i : Fin h) (ok : legal i = true) :
    (selector legal).Valid (fun v => v i) := by
  constructor
  · intro j
    by_cases e : j = 0 <;> simp [selector, e, ok]
  · intro j k
    by_cases e : j = k
    · subst k
      simp [selector]
    · by_cases same : i = j
      · subst j
        simp [selector, e, unitMask]
      · simp [selector, e, unitMask, same]

/-- Decoding uses one label for every possible port of this block. -/
theorem selector_decode (legal : Cube h) {g : Cube h → Bool}
    (lin : Linear g) (ok : (selector legal).Valid g) :
    ∃ i, legal i = true ∧ ∀ v, g v = v i := by
  have someBit : ∃ i, g (unitMask i) = true := by
    by_contra! none
    have zero := linear_ext lin (g := fun _ => false) (fun _ _ => rfl)
      (fun i => by simpa using none i)
    have hit := ok.1 0
    rw [zero] at hit
    exact Bool.false_ne_true hit
  obtain ⟨i, hi⟩ := someBit
  have eq : g = (fun v => v i) := by
    apply linear_ext lin (fun _ _ => rfl)
    intro j
    by_cases e : i = j
    · subst j
      simpa [unitMask] using hi
    · have disjoint := ok.2 i j
      simp only [selector, ite_eq_right e, lin.zero, hi, Bool.true_and] at disjoint
      simpa [unitMask, e] using disjoint.symm
  have accepted := ok.1 1
  rw [eq] at accepted
  exact ⟨i, by simpa [selector] using accepted, fun v => congrFun eq v⟩

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet
