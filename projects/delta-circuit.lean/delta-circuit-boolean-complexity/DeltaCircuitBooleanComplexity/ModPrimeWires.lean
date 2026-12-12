import DeltaCircuitBooleanComplexity.ModPrimeBasis

namespace DeltaCircuit.BooleanComplexity.ModPrime

open MvPolynomial

variable {p t : Nat} [Fact p.Prime] {c : BoolCircuit}

abbrev Coins (p t : Nat) (c : BoolCircuit) := ∀ i : Site c, Seed p t (Port c i)

/-- Shared wires are assigned one polynomial, regardless of the number of
paths from the wire to the outputs. Only valid wires are observed. -/
noncomputable def Basis.wire (g : Basis p c) (A : Coins p t c) (w : Nat) :
    Poly p (Fin c.inputs) :=
  if hi : w < c.inputs then X ⟨w, hi⟩
  else if hg : w - c.inputs < c.nodes.length then
    let i : Site c := ⟨w - c.inputs, hg⟩
    (g.rule i).poly (A i) fun k =>
      have h := c.wellFormed i (source c i k) (List.get_mem ..)
      have : source c i k < w := by dsimp [i] at h ⊢; omega
      g.wire A (source c i k)
  else 0
termination_by w

variable (g : Basis p c) (A : Coins p t c)

theorem Basis.wire_input (i : Fin c.inputs) : g.wire A i.val = X i := by
  rw [Basis.wire, dite_eq_left i.isLt]

theorem Basis.wire_node (i : Site c) :
    g.wire A (c.inputs + i.val) =
      (g.rule i).poly (A i) (fun k => g.wire A (source c i k)) := by
  conv_lhs => rw [Basis.wire]
  have past : ¬ c.inputs + i.val < c.inputs := by omega
  have valid : c.inputs + i.val - c.inputs < c.nodes.length := by omega
  rw [dite_eq_right past, dite_eq_left valid]
  have idx : (⟨c.inputs + i.val - c.inputs, valid⟩ : Site c) = i :=
    Fin.ext (Nat.add_sub_cancel_left _ _)
  exact congrArg (fun j : Site c =>
    (g.rule j).poly (A j) (fun k => g.wire A (source c j k))) idx

theorem wire_induction (c : BoolCircuit) (P : Nat → Prop)
    (input : ∀ i : Fin c.inputs, P i.val)
    (node : ∀ i : Site c, (∀ k : Port c i, P (source c i k)) → P (c.inputs + i.val))
    (w : Nat) (valid : w < c.wireCount) : P w := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hi : w < c.inputs
    · exact input ⟨w, hi⟩
    · unfold Circuit.wireCount at valid
      let i : Site c := ⟨w - c.inputs, by omega⟩
      have eq : c.inputs + i.val = w := by dsimp [i]; omega
      rw [← eq]
      apply node i
      intro k
      have lt := c.wellFormed i (source c i k) (List.get_mem ..)
      rw [eq] at lt
      exact ih _ lt (lt.trans valid)

/-- Each gate multiplies the degree budget by at most t(p-1). -/
theorem Basis.wire_degree (ht : 1 ≤ t) (w : Nat) (valid : w < c.wireCount) :
    (g.wire A w).totalDegree ≤ (t * (p - 1)) ^ c.wireDepth w := by
  have hp : p.Prime := Fact.out
  have pos : 0 < t * (p - 1) := Nat.mul_pos ht (by have := hp.two_le; omega)
  refine wire_induction c (fun j => (g.wire A j).totalDegree ≤
    (t * (p - 1)) ^ c.wireDepth j) ?_ ?_ w valid
  · intro i
    rw [g.wire_input, totalDegree_X, c.wireDepth_input i.isLt, pow_zero]
  · intro i ih
    obtain ⟨depth, earlier⟩ := c.wireDepth_gate i
    rw [g.wire_node]
    let d := c.wireDepth (c.inputs + i.val)
    refine ((g.rule i).degree (A i) _ (D := (t * (p - 1)) ^ (d - 1)) ht ?_).trans ?_
    · intro k
      have lt : c.wireDepth (source c i k) < d := earlier _ (List.get_mem ..)
      exact (ih k).trans (Nat.pow_le_pow_right pos (by omega))
    · rw [← pow_succ', Nat.sub_add_cancel depth]

def Basis.fails (a : Nat → Bool) (i : Site c) (B : Coins p t c) : Prop :=
  (g.rule i).bad (fun k => a (source c i k)) (B i)

instance (a : Nat → Bool) (i : Site c) (B : Coins p t c) :
    Decidable (g.fails a i B) := by unfold Basis.fails; infer_instance

/-- A correct evaluation follows from avoiding bad tests on the true
assignment. No conditioning on the success of earlier gates is required. -/
theorem Basis.wire_correct (x : Fin c.inputs → Bool) (a : Nat → Bool)
    (input : ∀ i : Fin c.inputs, a i.val = x i) (run : c.Consistent a)
    (good : ∀ i, ¬ g.fails a i A) (w : Nat) (valid : w < c.wireCount) :
    eval (fun j => bit p (x j)) (g.wire A w) = bit p (a w) := by
  refine wire_induction c (fun j =>
    eval (fun k => bit p (x k)) (g.wire A j) = bit p (a j)) ?_ ?_ w valid
  · intro i
    rw [g.wire_input, eval_X, input i]
  · intro i ih
    rw [g.wire_node, run i, g.sound i]
    exact (g.rule i).correct (A i) _ _ _ ih (good i)

end DeltaCircuit.BooleanComplexity.ModPrime
