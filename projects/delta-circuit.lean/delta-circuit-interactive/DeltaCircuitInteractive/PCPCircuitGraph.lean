import DeltaCircuitInteractive.PCPCircuitScore
import DeltaCircuitInteractive.PCPScheduleScore
import DeltaCircuitInteractive.PCPGraphCost
import DeltaCircuitInteractive.PCPApproximation

namespace DeltaCircuit.Interactive.PCP.CircuitSAT.Problem

variable {σ : GateSpecification Bool Bool} {m : ℕ} (C : Problem σ m)

theorem yes_indepNum (sat : C.Sat) : ((checker σ m).graph C).indepNum = m+1 := by
  obtain ⟨w, hw⟩ := complete σ m C sat
  have lower := hw.trans ((checker σ m).accepted_le C w)
  obtain ⟨z, hz⟩ := (checker σ m).optimum C
  have upper := (checker σ m).verifier.partition C z
  rw [hz, Fintype.card_fin] at upper
  omega

theorem no_indepNum (unsat : ¬ C.Sat) : ((checker σ m).graph C).indepNum = m := by
  obtain ⟨w, hw, _⟩ := C.no_exact unsat
  obtain ⟨z, hz⟩ := (checker σ m).optimum C
  exact le_antisymm (hz.ge.trans (sound σ m C unsat z))
    (hw.ge.trans ((checker σ m).accepted_le C w))

theorem indepNum_iff : ((checker σ m).graph C).indepNum = m+1 ↔ C.Sat := by
  refine ⟨fun h => ?_, C.yes_indepNum⟩
  by_contra unsat
  exact Nat.ne_of_lt (Nat.lt_succ_self m) ((C.no_indepNum unsat).symm.trans h)

/-- The reduction does not require the graph solver to know the source circuit. -/
def adjacency : List (List Bool) := (checker σ m).matrix C (List.finRange (m+1))

theorem adjacency_size : C.adjacency.length ≤ (m+1) * 8 :=
  ((checker σ m).numbered_matrix C).2

theorem adjacency_correct {estimate : List (List Bool) → ℕ} (exactSize : MatrixApprox 1 estimate) :
    estimate C.adjacency = m+1 ↔ C.Sat := by
  obtain ⟨lo, hi⟩ := (checker σ m).matrix_approx exactSize (List.finRange (m+1))
    (List.nodup_finRange _) List.mem_finRange C
  rw [one_mul] at hi
  rw [adjacency, le_antisymm lo hi, indepNum_iff]

end DeltaCircuit.Interactive.PCP.CircuitSAT.Problem
