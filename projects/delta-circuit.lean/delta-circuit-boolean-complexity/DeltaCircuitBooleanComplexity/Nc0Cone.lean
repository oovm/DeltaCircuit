import DeltaCircuitBooleanComplexity.ModPrimeWires

namespace DeltaCircuit.BooleanComplexity

open Finset ModPrime

def BinaryBasis (c : BoolCircuit) : Prop :=
  DeMorganCircuit c ∧ ∀ i : Site c, (c.nodes.get i).sources.length ≤ 2

def InNC0 := InConstantDepth BinaryBasis

theorem nc0_subset_ac0 {f : ∀ n, BooleanFn n} (h : InNC0 f) : InAC0 f := by
  obtain ⟨r, a, k, N, family⟩ := h
  refine ⟨r, a, k, N, fun n hn => ?_⟩
  obtain ⟨c, inputs, gates, rest⟩ := family n hn
  exact ⟨c, inputs, gates.1, rest⟩

/-- A backward cone for any shared DAG. Only incoming ports are bounded.
Every consistent evaluation agrees on the wire for inputs agreeing on the cone. -/
theorem dag_wire_cone (c : BoolCircuit) (b : Nat) (pos : 1 ≤ b)
    (bound : ∀ i : Site c, (c.nodes.get i).sources.length ≤ b)
    (j : Nat) (valid : j < c.wireCount) :
    ∃ S : Finset (Fin c.inputs), S.card ≤ b ^ c.wireDepth j ∧
      ∀ x y : Nat → Bool, c.Consistent x → c.Consistent y →
        (∀ i ∈ S, x i.val = y i.val) → x j = y j := by
  refine wire_induction c (fun w => ∃ S : Finset (Fin c.inputs), S.card ≤ b ^ c.wireDepth w ∧
    ∀ x y : Nat → Bool, c.Consistent x → c.Consistent y →
      (∀ i ∈ S, x i.val = y i.val) → x w = y w) ?_ ?_ j valid
  · intro i
    exact ⟨{i}, by simp [c.wireDepth_input i.isLt], fun _ _ _ _ h => h i (mem_singleton_self _)⟩
  · intro i ih
    choose sets size same using ih
    let d := c.wireDepth (c.inputs + i.val)
    have hpos : 0 < d := (c.wireDepth_gate i).1
    refine ⟨univ.biUnion sets, ?_, ?_⟩
    · refine (card_biUnion_le_card_mul univ sets (b ^ (d-1)) ?_).trans ?_
      · intro k _
        have earlier : c.wireDepth (source c i k) < d :=
          (c.wireDepth_gate i).2 _ (List.get_mem ..)
        exact (size k).trans (Nat.pow_le_pow_right pos (by omega))
      · rw [card_fin]
        exact (Nat.mul_le_mul_right _ (bound i)).trans
          (by rw [← pow_succ', Nat.sub_add_cancel hpos])
    · intro x y hx hy agree
      rw [hx i, hy i]
      unfold Node.evaluate
      apply congrArg (c.nodes.get i).gate.evaluate
      funext k
      let p := Fin.cast (c.nodes.get i).sources_length.symm k
      exact same p x y hx hy fun a ha => agree a (mem_biUnion.mpr ⟨p, mem_univ _, ha⟩)

theorem binary_output_cone (c : BoolCircuit) (binary : BinaryBasis c)
    (port : Fin c.outputs.length) (f : BooleanFn c.inputs) (computes : ComputesAt c port f) :
    ∃ S : Finset (Fin c.inputs), S.card ≤ 2 ^ c.depth ∧
      ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y := by
  obtain ⟨S, size, same⟩ := dag_wire_cone c 2 (by decide) binary.2 _
    (c.outputs_valid _ (List.get_mem _ port))
  refine ⟨S, size.trans (Nat.pow_le_pow_right (by decide) (c.wireDepth_le _)), ?_⟩
  have eval (x : Fin c.inputs → Bool) : ∃ a : Nat → Bool,
      (∀ i : Fin c.inputs, a i.val = x i) ∧ c.Consistent a ∧ a (c.outputs.get port) = f x := by
    obtain ⟨y, dy, run⟩ := c.exists_dualCompiled x (fun _ => false)
    have base := valueProjectionSound c _ _ _ _ run
    have out := computes x y base
    obtain ⟨a, input, output, consistent⟩ := base
    exact ⟨a, input, consistent, (output port).trans out⟩
  intro x y agree
  obtain ⟨a, ha, ca, ea⟩ := eval x
  obtain ⟨b, hb, cb, eb⟩ := eval y
  rw [← ea, ← eb]
  exact same a b ca cb (fun i hi => by rw [ha i, hb i, agree i hi])

end DeltaCircuit.BooleanComplexity
