import DeltaCircuit.WireDepth
import DeltaCircuitBooleanComplexity.Ac0Iteration
import DeltaCircuitBooleanComplexity.TransparentLowerBound

namespace DeltaCircuit.BooleanComplexity

abbrev BoolCircuit := Circuit Bool Bool booleanSpecification

/-- OR of signed literals, or its complement. Includes AND, OR, NOT, constants
and projections. No bound on the number or multiplicity of incoming wires. -/
def DeMorganNode (g : Node Bool Bool booleanSpecification) : Prop :=
  ∃ (sign : Nat → Bool) (invert : Bool), ∀ a : Nat → Bool,
    g.evaluate a = (g.sources.any (fun j => a j != sign j) != invert)

def DeMorganCircuit (c : BoolCircuit) : Prop :=
  ∀ i : Fin c.nodes.length, DeMorganNode (c.nodes.get i)

variable {n m w d r : Nat}

private theorem signed_disjunction (xs : List Nat) (sign : Nat → Bool)
    (a : (Fin m → Bool) → Nat → Bool)
    (low : ∀ j ∈ xs, HasTree w (fun x => a x j)) :
    Narrow w (fun x => xs.any fun j => a x j != sign j) := by
  induction xs with
  | nil => exact Narrow.zero w
  | cons j js ih =>
    have h := low j (by simp)
    have lit : Narrow w (fun x => a x j != sign j) := by
      cases hs : sign j
      · simpa [hs] using h.narrow
      · simpa [hs] using h.neg.narrow
    exact lit.or (ih (fun i hi => low i (List.mem_cons_of_mem _ hi)))

private theorem gate_switch (g : Node Bool Bool booleanSpecification)
    (gate : DeMorganNode g) (a : (Fin m → Bool) → Nat → Bool)
    (low : ∀ j ∈ g.sources, HasTree w (fun x => a x j)) :
    Switchable w (fun x => g.evaluate (a x)) := by
  obtain ⟨sign, invert, eq⟩ := gate
  have h := signed_disjunction g.sources sign a low
  cases invert with
  | false => exact Or.inl (by simpa [eq] using h)
  | true =>
    have neg := (Switchable.neg (Or.inl h : Switchable w
      (fun x => g.sources.any fun j => a x j != sign j)))
    simpa [eq] using neg

variable (c : BoolCircuit)

private theorem wire_cases (i : Fin c.wireCount) :
    i.val < c.inputs ∨ ∃ j : Fin c.nodes.length, i.val = c.inputs + j.val := by
  have valid := i.isLt
  unfold Circuit.wireCount at valid
  by_cases hi : i.val < c.inputs
  · exact Or.inl hi
  · exact Or.inr ⟨⟨i.val - c.inputs, by omega⟩, by simp; omega⟩

/-- Use a single consistent base assignment for all fan-outs of each wire. -/
theorem face_sensitive_circuit_lower_bound (gates : DeMorganCircuit c)
    (port : Fin c.outputs.length) (f : BooleanFn c.inputs)
    (computes : ComputesAt c port f) (flips : FaceSensitive d f)
    (depth : c.depth ≤ r) (hd : 2 ≤ d) (room : d * (16 * d + 1) ^ r ≤ c.inputs) :
    2 ^ d ≤ c.wireCount := by
  have runs : ∀ x : Fin c.inputs → Bool, ∃ a : Nat → Bool,
      (∀ i : Fin c.inputs, a i = x i) ∧ c.Consistent a ∧ a (c.outputs.get port) = f x := by
    intro x
    obtain ⟨y, dy, run⟩ := c.exists_dualCompiled x (fun _ => false)
    have base := valueProjectionSound c _ _ _ _ run
    obtain ⟨a, input, output, consistent⟩ := base
    exact ⟨a, input, consistent, (output port).trans (computes x y ⟨a, input, output, consistent⟩)⟩
  choose a input consistent result using runs
  let fn := fun i : Fin c.wireCount => fun x => a x i.val
  let level := fun i : Fin c.wireCount => c.wireDepth i.val
  have start : TreeStage fn level id 0 (d - 1) := by
    intro i hi
    rcases wire_cases c i with h | ⟨j, hj⟩
    · let p : Fin c.inputs := ⟨i.val, h⟩
      refine ⟨.node p (.leaf false) (.leaf true), by simp; omega, ?_⟩
      intro x
      change _ = a x p.val
      rw [input x p]
      cases hx : x p <;> simp [hx]
    · have pos := (c.wireDepth_gate j).1
      change c.wireDepth i.val ≤ 0 at hi
      rw [hj] at hi
      omega
  have step : CanAdvance fn level := by
    intro m k w E prev i hi
    rcases wire_cases c i with h | ⟨j, hj⟩
    · exact Or.inl (prev i (by unfold level; rw [c.wireDepth_input h]; omega)).narrow
    · change c.wireDepth i.val ≤ k + 1 at hi
      rw [hj] at hi
      have eq : fn i ∘ E = fun x => (c.nodes.get j).evaluate (a (E x)) := by
        funext x
        change a (E x) i.val = _
        rw [hj, consistent (E x) j]
      rw [eq]
      apply gate_switch _ (gates j) (a ∘ E)
      intro s hs
      have valid : s < c.wireCount := by
        have early := c.wellFormed j s hs
        unfold Circuit.wireCount
        omega
      exact prev ⟨s, valid⟩ (by
        change c.wireDepth s ≤ k
        have lt := (c.wireDepth_gate j).2 s hs
        omega)
  let out : Fin c.wireCount := ⟨c.outputs.get port, c.outputs_valid _ (List.get_mem _ _)⟩
  have eq : fn out = f := funext result
  have final : FaceSensitive d (fn out) := eq.symm ▸ flips
  have bound := face_sensitive_sites_lower_bound fn level start step out final
    (le_trans (c.wireDepth_le out.val) depth) hd room
  simpa only [Fintype.card_fin] using bound

theorem sensitive_circuit_lower_bound (gates : DeMorganCircuit c)
    (port : Fin c.outputs.length) (f : BooleanFn c.inputs)
    (computes : ComputesAt c port f) (flips : FlipsEveryBit f)
    (depth : c.depth ≤ r) (hd : 2 ≤ d) (room : d * (16 * d + 1) ^ r ≤ c.inputs) :
    2 ^ d ≤ c.wireCount := by
  exact face_sensitive_circuit_lower_bound c gates port f computes flips.faceSensitive depth hd room

theorem parity_circuit_lower_bound (gates : DeMorganCircuit c)
    (port : Fin c.outputs.length) (computes : ComputesAt c port (parity c.inputs))
    (depth : c.depth ≤ r) (hd : 2 ≤ d) (room : d * (16 * d + 1) ^ r ≤ c.inputs) :
    2 ^ d ≤ c.inputs + c.size :=
  sensitive_circuit_lower_bound c gates port _ computes (parity_flip _) depth hd room

end DeltaCircuit.BooleanComplexity
