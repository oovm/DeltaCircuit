import DeltaCircuitInteractive.PCPClauseWitness

namespace DeltaCircuit.Interactive.PCP.ThreeCNF

open Hadamard Hadamard.Alphabet BLR Finset

variable {A R : Type} {k : ℕ}

variable (F : R → View A k)

theorem pattern_score (w : A → Bool) (r : R) (b : Cube k) :
    weight (fun j => !(compile F (r,b,j)).holds (extend F w)) =
      if b = answers (F r) w then bit (!View.accepts F w r) else 0 := by
  classical
  rw [weight, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [start_ok, step_ok, Bool.not_true, show bit false = 0 by rfl, sum_const_zero,
    add_zero]
  change bit (!(unitClause (aux r b (Fin.last k)) false).holds (extend F w)) = _
  rw [unit_holds]
  change bit (!(flag F w r b (Fin.last k) == false)) = _
  have h := last_flag F w r b
  by_cases eq : b = answers (F r) w <;> cases hv : View.accepts F w r <;>
    cases hf : flag F w r b (Fin.last k) <;> simp_all [bit]

theorem row_score (w : A → Bool) (r : R) :
    weight (fun z : Cube k × Slot k => !(compile F (r,z)).holds (extend F w)) =
      bit (!View.accepts F w r) := by
  rw [weight_pair]
  simp only [pattern_score]
  simp

variable [Fintype R]

def rejected (w : A → Bool) := weight fun r => !View.accepts F w r

theorem project (v : Var A R k → Bool) :
    rejected F (original v) ≤ unsatCount (compile F) v := by
  rw [rejected, weight, unsatCount, weight_pair]
  exact sum_le_sum fun r _ => row_lower F v r

theorem extension_score (w : A → Bool) :
    unsatCount (compile F) (extend F w) = rejected F w := by
  rw [unsatCount, weight_pair, rejected, weight]
  exact sum_congr rfl fun r _ => row_score F w r

theorem optimum (w : A → Bool) :
    IsLeast {n | ∃ v, original v = w ∧ unsatCount (compile F) v = n} (rejected F w) := by
  refine ⟨⟨extend F w, original_extend F w, extension_score F w⟩, ?_⟩
  rintro _ ⟨v, rfl, rfl⟩
  exact project F v

end DeltaCircuit.Interactive.PCP.ThreeCNF
