import DeltaCircuitBooleanComplexity.Ac0Iteration

namespace DeltaCircuit.BooleanComplexity.Ac0Formula

variable {n d r : Nat}

/-- No restriction on bottom fan-in, occurrence multiplicities or negation depth. -/
theorem sensitive_formula_lower_bound (F : Ac0Formula n)
    (flips : FlipsEveryBit F.evaluate) (depth : F.depth ≤ r)
    (hd : 2 ≤ d) (room : d * (16 * d + 1) ^ r ≤ n) :
    2 ^ d ≤ F.size := by
  let site := F.sites.get
  let fn := fun i => (site i).evaluate
  let level := fun i => (site i).depth
  have initial : TreeStage fn level id 0 (d - 1) :=
    fun i hi => (site i).depth_zero_tree (by omega) hi
  have step : CanAdvance fn level := by
    intro m k w E prev i hi
    have low : Below F.sites E k w := by
      intro g hg h
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hg
      exact prev j h
    exact F.switchable_sites E low (site i) (List.get_mem _ _) hi
  obtain ⟨o, ho⟩ := List.mem_iff_get.mp F.mem_sites
  change site o = F at ho
  have target : FlipsEveryBit (fn o) := by unfold fn; rw [ho]; exact flips
  have hdepth : level o ≤ r := by unfold level; rw [ho]; exact depth
  simpa only [Fintype.card_fin, length_sites] using
    sensitive_sites_lower_bound fn level initial step o target hdepth hd room

theorem parity_formula_lower_bound (F : Ac0Formula n)
    (computes : ∀ x, F.evaluate x = parity n x) (depth : F.depth ≤ r)
    (hd : 2 ≤ d) (room : d * (16 * d + 1) ^ r ≤ n) :
    2 ^ d ≤ F.size :=
  F.sensitive_formula_lower_bound (by rw [funext computes]; exact parity_flip n) depth hd room

end DeltaCircuit.BooleanComplexity.Ac0Formula
