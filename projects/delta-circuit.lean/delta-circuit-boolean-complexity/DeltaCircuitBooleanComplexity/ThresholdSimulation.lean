import DeltaCircuitBooleanComplexity.ThresholdCompression

namespace DeltaCircuit.BooleanComplexity.ModPrime

variable {p n d w : Nat} [Fact p.Prime] {c : BoolCircuit}

/-- A single node consumes at most three layers, with fan-in controlled
by the total number of distinct wires, irrespective of port multiplicity. -/
theorem Rule.simulate {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (r : Rule ι) (src : ι → κ) (b : κ → BooleanFn n)
    (width : Fintype.card κ * p + 2 ≤ w)
    (sub : ∀ i, Threshold n w d (b (src i))) :
    Threshold n w (d+3) (fun x => r.value p (fun i => b (src i) x)) := by
  have hp : p.Prime := Fact.out
  cases r with
  | disj sign invert =>
    have hw : Fintype.card κ * 2 ≤ w :=
      (Nat.mul_le_mul_left _ hp.two_le).trans (by omega)
    exact ((compressed_or src b sign hw sub).sign invert).pad (by omega)
  | modular invert =>
    exact (compressed_mod src b hp.pos (by omega) (by omega) sub).sign invert

/-- Simulate all wires of a common true assignment. The induction uses
wire depth for the budget, independently of the topological numbering. -/
theorem Basis.simulate_wire (g : Basis p c)
    (a : (Fin c.inputs → Bool) → Nat → Bool)
    (input : ∀ x (i : Fin c.inputs), a x i.val = x i)
    (run : ∀ x, c.Consistent (a x))
    (width : c.wireCount * p + 2 ≤ w) (j : Nat) (valid : j < c.wireCount) :
    Threshold c.inputs w (3 * c.wireDepth j) (fun x => a x j) := by
  refine wire_induction c (fun s => Threshold c.inputs w (3 * c.wireDepth s)
    (fun x => a x s)) ?_ ?_ j valid
  · intro i
    simp only [input, c.wireDepth_input i.isLt, Nat.mul_zero]
    exact .input i
  · intro i ih
    let src : Port c i → Fin c.wireCount := fun k =>
      ⟨source c i k, by
        have h := c.wellFormed i _ (List.get_mem _ k)
        unfold Circuit.wireCount
        unfold source
        omega⟩
    let b : Fin c.wireCount → BooleanFn c.inputs := fun s x => a x s.val
    let D := c.wireDepth (c.inputs + i.val)
    have eq : (fun x => a x (c.inputs + i.val)) =
        (fun x => (g.rule i).value p (fun k => b (src k) x)) := by
      funext x
      rw [run x i, g.sound i]
    rw [eq]
    have sub (k : Port c i) : Threshold c.inputs w (3 * (D-1)) (b (src k)) := by
      have lt : c.wireDepth (source c i k) < D := (c.wireDepth_gate i).2 _ (List.get_mem ..)
      exact (ih k).pad (by omega)
    have pos : 0 < D := (c.wireDepth_gate i).1
    exact ((g.rule i).simulate (p := p) src b (by simpa using width) sub).pad
      (show 3 * (D-1) + 3 ≤ 3 * D by omega)

theorem Basis.simulate (g : Basis p c) (port : Fin c.outputs.length)
    (f : BooleanFn c.inputs) (computes : ComputesAt c port f)
    (width : c.wireCount * p + 2 ≤ w) (depth : c.depth ≤ d) :
    Threshold c.inputs w (3 * d) f := by
  have runs : ∀ x : Fin c.inputs → Bool, ∃ a : Nat → Bool,
      (∀ i : Fin c.inputs, a i = x i) ∧ c.Consistent a ∧ a (c.outputs.get port) = f x := by
    intro x
    obtain ⟨y, dy, run⟩ := c.exists_dualCompiled x (fun _ => false)
    have base := valueProjectionSound c _ _ _ _ run
    have result := computes x y base
    obtain ⟨a, input, output, consistent⟩ := base
    exact ⟨a, input, consistent, (output port).trans result⟩
  choose a input run result using runs
  have h := g.simulate_wire a input run width _ (c.outputs_valid _ (List.get_mem _ port))
  rw [show (fun x => a x (c.outputs.get port)) = f from funext result] at h
  exact h.pad (Nat.mul_le_mul_left 3 ((c.wireDepth_le _).trans depth))

end DeltaCircuit.BooleanComplexity.ModPrime
