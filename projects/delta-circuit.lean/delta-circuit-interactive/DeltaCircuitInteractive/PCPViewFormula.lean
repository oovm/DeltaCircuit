import DeltaCircuitInteractive.PCPViewCompiler
import DeltaCircuitInteractive.PCPExpansionRoutingCost

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset Cloud Cloud.Expansion

namespace Stage

abbrev Atom (S : Stage) := ThreeCNF.Var (Address ↥(used S.graph) S.R 512) (Tapes S.R 512) 9
abbrev ClauseId (S : Stage) := ThreeCNF.Row (Tapes S.R 512) 9

def formula (S : Stage) : ThreeCNF.Formula S.Atom S.ClauseId :=
  ThreeCNF.compile (views (restrictEdges S.graph))

def clauseIndex (S : Stage) : S.ClauseId ≃ Fin (Fintype.card S.ClauseId) :=
  exactIndex (Coins.rowIndex (Coins.tapeIndex S.index 512) 9)

def rowFactor (q : ℕ) := 2^Coins.overhead q * ThreeCNF.factor 9
def atomFactor (q : ℕ) := 2 * 2^q + 2^(q*q) + 2^Coins.overhead q * (2^9 * (9+1))

theorem formula_counts {V R : Type} [Fintype R] [DecidableEq V] {q : ℕ}
    (E : Instance V R q) :
    Fintype.card (ThreeCNF.Row (Tapes R q) 9) = Fintype.card R * rowFactor q ∧
    Fintype.card (ThreeCNF.Var (Address ↥(used E) R q) (Tapes R q) 9) ≤
      Fintype.card R * atomFactor q := by
  constructor
  · rw [ThreeCNF.row_count, tape_count, Nat.mul_assoc (Fintype.card R)]
    rfl
  · rw [ThreeCNF.variable_count, tape_count, atomFactor, Nat.mul_add (Fintype.card R)]
    exact Nat.add_le_add (restricted_proof_size E) (Nat.mul_assoc _ _ _).le

theorem formula_size (S : Stage) :
    Fintype.card S.ClauseId = Fintype.card S.R * rowFactor 512 ∧
    Fintype.card S.Atom ≤ Fintype.card S.R * atomFactor 512 :=
  formula_counts S.graph

theorem formula_complete (S : Stage) (h : Sat S.graph) :
    ∃ v, ∀ r, (S.formula r).holds v = true := by
  obtain ⟨v, ok⟩ := ThreeCNF.nine_complete _ ((restrict_iff S.graph).mpr h)
  exact ⟨v, fun r => (ThreeCNF.inspect_accept _ _ _).symm.trans (ok r)⟩

theorem formula_gap (S : Stage) {b : ℕ} (h : Far S.graph 1 b) (v : S.Atom → Bool) :
    Fintype.card S.ClauseId ≤ 1081344 * b * ThreeCNF.unsatCount S.formula v := by
  have bound := ThreeCNF.nine_gap _ (restrict_far S.graph h) v
  rw [one_mul, ThreeCNF.inspect_rejected] at bound
  exact bound

end Stage

/-- The recursive construction uses bounded seeds. The bounds concern its
output, not the running time of the implementation. -/
theorem circuit_formula {σ : GateSpecification Bool Bool} {m : ℕ}
    (C : CircuitSAT.Problem σ m) :
    let S := compile Routing.stored C
    let M := edgeCoefficient * (m+1)^(Coins.bits growth + 1)
    0 < Fintype.card S.ClauseId ∧ Fintype.card S.ClauseId ≤ M * Stage.rowFactor 512 ∧
      Fintype.card S.Atom ≤ M * Stage.atomFactor 512 ∧
      (C.Sat → ∃ v, ∀ r, (S.formula r).holds v = true) ∧
      (¬ C.Sat → ∀ v, Fintype.card S.ClauseId ≤
        1081344 * thresholdDen * ThreeCNF.unsatCount S.formula v) := by
  obtain ⟨pos, size, sat, gap⟩ := compile_spec Routing.stored_valid C
  obtain ⟨rows, atoms⟩ := (compile Routing.stored C).formula_size
  refine ⟨?_, rows.trans_le (Nat.mul_le_mul_right _ size),
    atoms.trans (Nat.mul_le_mul_right _ size),
    fun yes => Stage.formula_complete _ (sat.mpr yes),
    fun no => Stage.formula_gap _ (gap no)⟩
  rw [rows]
  exact Nat.mul_pos pos (Nat.mul_pos (pow_pos (by decide) _) (by decide))

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
