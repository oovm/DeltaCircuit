import DeltaCircuitBooleanComplexity.ModPrimeWires

namespace DeltaCircuit.BooleanComplexity.ModPrime

open MvPolynomial

variable {p t n : Nat} [Fact p.Prime] {c : BoolCircuit}

def error (f : BooleanFn n) (P : Poly p (Fin n)) (x : Fin n → Bool) : Prop :=
  eval (fun i => bit p (x i)) P ≠ bit p (f x)

noncomputable instance (f : BooleanFn n) (P : Poly p (Fin n)) (x : Fin n → Bool) :
    Decidable (error f P x) := by unfold error; infer_instance

noncomputable def errors (f : BooleanFn n) (P : Poly p (Fin n)) : Nat :=
  Fintype.card {x // error f P x}

variable (g : Basis p c) (port : Fin c.outputs.length) (f : BooleanFn c.inputs)

theorem Basis.local_count (a : Nat → Bool) (i : Site c) :
    Fintype.card {A : Coins p t c // g.fails a i A} * p ^ t ≤
      Fintype.card (Coins p t c) := by
  let b := fun k => a (source c i k)
  exact marginal_bound (fun j : Site c => Seed p t (Port c j)) i
    ((g.rule i).bad b) ((g.rule i).bad_bound b)

/-- Every output error has a witness among the gates of the original DAG.
A fan-out is never charged once per path. -/
theorem Basis.pointwise (computes : ComputesAt c port f) (x : Fin c.inputs → Bool) :
    Fintype.card {A : Coins p t c // error f (g.wire A (c.outputs.get port)) x} * p ^ t ≤
      c.size * Fintype.card (Coins p t c) := by
  obtain ⟨y, dy, run⟩ := c.exists_dualCompiled x (fun _ => false)
  have base := valueProjectionSound c _ _ _ _ run
  have result := computes x y base
  obtain ⟨a, input, output, consistent⟩ := base
  have cover (A : Coins p t c) (bad : error f (g.wire A (c.outputs.get port)) x) :
      ∃ i, g.fails a i A := by
    by_contra! good
    apply bad
    rw [g.wire_correct A x a input consistent good _ (c.outputs_valid _ (List.get_mem ..)),
      output port, result]
  have h := union_bound (fun A : Coins p t c =>
      error f (g.wire A (c.outputs.get port)) x)
    (fun i => g.fails a i) cover (fun i => g.local_count a i)
  simpa only [Site, Fintype.card_fin, Circuit.size] using h

include g in
/-- Finite Razborov–Smolensky approximation bound. The same polynomial is
used on the entire Boolean cube, with no distribution over circuits. -/
theorem Basis.approximation (computes : ComputesAt c port f) (ht : 1 ≤ t) :
    ∃ P : Poly p (Fin c.inputs), P.totalDegree ≤ (t * (p - 1)) ^ c.depth ∧
      errors f P * p ^ t ≤ c.size * 2 ^ c.inputs := by
  have pos : 0 < t * (p - 1) :=
    Nat.mul_pos ht (by have hp : p.Prime := Fact.out; have := hp.two_le; omega)
  obtain ⟨A, bound⟩ := fix_seed (fun x (A : Coins p t c) =>
    error f (g.wire A (c.outputs.get port)) x) (g.pointwise port f computes)
  refine ⟨g.wire A (c.outputs.get port), ?_, ?_⟩
  · exact (g.wire_degree A ht _ (c.outputs_valid _ (List.get_mem ..))).trans
      (Nat.pow_le_pow_right pos (c.wireDepth_le _))
  · rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at bound
    exact bound

end DeltaCircuit.BooleanComplexity.ModPrime
