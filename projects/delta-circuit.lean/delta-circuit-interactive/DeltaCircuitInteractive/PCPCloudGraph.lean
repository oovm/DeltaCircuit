import DeltaCircuitInteractive.PCPConstraintGap

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet

/-- One permutation for each outgoing port gives equally many incoming
and outgoing checks. A self-loop counts once in each direction. -/
structure Regular (P : Type) (d q : ℕ) where
  step : Fin d → Equiv.Perm P
  test : P → Fin d → Fin q → Fin q → Bool

def Regular.graph {P : Type} {d q : ℕ} (G : Regular P d q) : Instance P (P × Fin d) q :=
  fun p => ⟨p.1, G.step p.2 p.1, G.test p.1 p.2⟩

namespace Cloud

abbrev Port (R : Type) := R × Bool

variable {V R : Type} {d q : ℕ} (E : Instance V R q)

def owner (x : Port R) : V := if x.2 then (E x.1).right else (E x.1).left

def across (R : Type) : Equiv.Perm (Port R) where
  toFun x := (x.1, !x.2)
  invFun x := (x.1, !x.2)
  left_inv x := by simp
  right_inv x := by simp

/-- All consistency checks stay among occurrences of one original vertex. -/
structure Wiring (d : ℕ) where
  route : Fin d → Equiv.Perm (Port R)
  same : ∀ i x, owner E (route i x) = owner E x

def external : Instance (Port R) R q :=
  fun r => ⟨(r,false), (r,true), (E r).allow⟩

variable {E} (W : Wiring E d)

/-- The two orientations check the same predicate, even for an
asymmetric relation. All other ports check equality. -/
def split : Regular (Port R) (d+1) q where
  step := Fin.cases (across R) W.route
  test x := Fin.cases (if x.2 then fun a b => (E x.1).allow b a else (E x.1).allow)
    (fun _ => fun a b => a == b)

theorem original (f : Port R → Fin q) (x : Port R) :
    ((split W).graph (x,0)).passes f = (external E x.1).passes f := by
  rcases x with ⟨r, b⟩
  cases b <;> rfl

theorem consistency (f : Port R → Fin q) (x : Port R) (i : Fin d) :
    ((split W).graph (x,i.succ)).passes f = (f x == f (W.route i x)) := by
  simp only [Regular.graph, split, Edge.passes, Fin.cases_succ]

theorem split_sat (sat : Sat E) : Sat (split W).graph := by
  obtain ⟨f, ok⟩ := sat
  refine ⟨f ∘ owner E, ?_⟩
  rintro ⟨x,i⟩
  cases i using Fin.cases with
  | zero => rw [original]; exact ok x.1
  | succ j => simp [consistency, W.same]

theorem split_size [Fintype R] :
    Fintype.card (Port R) = Fintype.card R * 2 ∧
      Fintype.card (Port R × Fin (d+1)) = Fintype.card R * 2 * (d+1) := by
  simp [Port, Fintype.card_prod]

end Cloud
end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet
