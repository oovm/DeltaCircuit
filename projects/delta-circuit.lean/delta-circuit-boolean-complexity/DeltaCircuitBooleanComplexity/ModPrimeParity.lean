import DeltaCircuitBooleanComplexity.ModPrimeSeparation
import DeltaCircuitBooleanComplexity.Ac0ParitySeparation

namespace DeltaCircuit.BooleanComplexity.ModPrime

/-- PARITY accepts odd weights; the zero-residue gate accepts even weights. -/
theorem parity_mod_two (n : Nat) (x : Fin n → Bool) :
    parity n x = (modGate 2 x != true) := by
  induction n with
  | zero => simp [parity, modGate]
  | succ n ih =>
    rw [parity, ih]
    unfold modGate
    rw [Fin.sum_univ_succ]
    cases hx : x 0
    · simp
    · have flip (m : Nat) : (2 ∣ 1 + m) ↔ ¬ (2 ∣ m) := by omega
      simp [flip]
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      omega

private theorem parity_rule (g : Node Bool Bool booleanSpecification)
    (h : DeMorganNode g ∨ ∃ m, g.gate = parityGate m) :
    ∃ r : Rule (Fin g.sources.length), ∀ a : Nat → Bool,
      g.evaluate a = r.value 2 (fun k => a (g.sources.get k)) := by
  rcases h with ⟨sign, invert, eq⟩ | ⟨m, hm⟩
  · refine ⟨.disj (fun k => sign (g.sources.get k)) invert, fun a => ?_⟩
    rw [eq, Rule.value]
    apply congrArg (· != invert)
    rw [Bool.eq_iff_iff, List.any_eq_true, anyPort_iff]
    constructor
    · rintro ⟨j, hj, hx⟩
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hj
      exact ⟨k, hx⟩
    · rintro ⟨k, hx⟩
      exact ⟨g.sources.get k, List.get_mem .., hx⟩
  · obtain ⟨gate, sources, len⟩ := g
    change gate = parityGate m at hm
    subst gate
    change sources.length = m at len
    subst m
    exact ⟨.modular true, fun a => parity_mod_two sources.length (fun k => a (sources.get k))⟩

/-- Reclassify each existing DAG node in place, preserving depth and size. -/
theorem parity_basis {c : BoolCircuit} (h : WithParity c) : Nonempty (Basis 2 c) := by
  choose rule sound using fun i => parity_rule (c.nodes.get i) (h i)
  exact ⟨⟨rule, sound⟩⟩

theorem parity_model_subset {f : ∀ n, BooleanFn n} (h : InAC0Mod2 f) : InAC0Mod 2 f := by
  obtain ⟨r, a, k, N, family⟩ := h
  refine ⟨r, a, k, N, fun n hn => ?_⟩
  obtain ⟨c, inputs, gates, rest⟩ := family n hn
  exact ⟨c, inputs, parity_basis gates, rest⟩

/-- The middle class is literally the same predicate in the two inclusions. -/
theorem ac0_mod_two_tc0_chain :
    ({f | InAC0 f} ⊂ {f | InAC0Mod 2 f}) ∧
    ({f | InAC0Mod 2 f} ⊂ {f | InTC0 f}) := by
  refine ⟨⟨fun _ h => ac0_subset_ac0_mod 2 h, fun back => ?_⟩,
    ac0_mod_strict_subset_tc0 2⟩
  exact parity_not_in_ac0 (back (a := parity) (parity_model_subset parity_in_ac0_mod2))

end DeltaCircuit.BooleanComplexity.ModPrime
