import DeltaCircuitInteractive.PCPCircuitCells

namespace DeltaCircuit.Interactive.PCP.CircuitSAT.Problem

open Hadamard BLR

variable {σ : GateSpecification Bool Bool} {m : ℕ} (C : Problem σ m)

abbrev Addresses := Cube (dim C.dag.wireCount)
abbrev Randomness := System.Tapes (dim C.dag.wireCount) C.dag.wireCount (m+1)

/-- Only the public circuit is used to generate the queries and predicate. -/
def hadamard : Strategy Unit C.Addresses C.Randomness 7 where
  plan _ := (System.verifier _ _ _).plan (encode C.cells)
  read _ := (System.verifier _ _ _).read (encode C.cells)
  bound _ := (System.verifier _ _ _).bound (encode C.cells)

theorem hadamard_resources :
    let n := C.dag.wireCount
    let d := n + n*n
    Fintype.card C.Addresses = 2^d ∧
      Fintype.card C.Randomness = 2^(m+1+n+n+d+d) ∧
      ∀ r, (C.hadamard.plan () r).cost = 7 := by
  have count (k : ℕ) : Fintype.card (Cube k) = 2^k := by simp
  exact ⟨count (dim C.dag.wireCount), System.tapes _ _ _, fun _ => rfl⟩

theorem hadamard_complete (sat : C.Sat) :
    ∃ f : C.Addresses → Bool, ∀ r, C.hadamard.verifier.accept () r f = true := by
  obtain ⟨g, lin, ok⟩ := C.encoded_sat.mpr sat
  exact ⟨g, seven_perfect _ g lin ((encode C.cells).valid_pass g lin ok)⟩

theorem hadamard_reject (bad : ¬ C.Sat) (f : C.Addresses → Bool) :
    Fintype.card C.Randomness ≤ 24 * C.hadamard.verifier.rejected () f :=
  (encode C.cells).reject (fun h => bad (C.encoded_sat.mp h)) f

theorem hadamard_gap :
    (C.Sat → ∃ f, C.hadamard.verifier.accepted () f = Fintype.card C.Randomness) ∧
    (¬ C.Sat → ∀ f, 24 * C.hadamard.verifier.accepted () f ≤ 23 * Fintype.card C.Randomness) := by
  constructor
  · intro sat
    obtain ⟨f, h⟩ := C.hadamard_complete sat
    exact ⟨f, (Verifier.accepted_all_iff _ _ _).mpr h⟩
  · intro bad f
    have h := C.hadamard_reject bad f
    have total := C.hadamard.verifier.partition () f
    omega

end DeltaCircuit.Interactive.PCP.CircuitSAT.Problem
