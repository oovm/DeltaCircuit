import DeltaCircuitInteractive.PCPViewFormula

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset Cloud Cloud.Expansion

namespace Stage

def clauseVerifier (S : Stage) (b l : ℕ) :=
  Coins.clauses S.Atom S.clauseIndex b l

/-- Three queries per trial. Reducing soundness error requires counting
all trials, including slots padded to the next power of two. -/
theorem clause_check (S : Stage) {yes : Prop} {M b : ℕ}
    (pos : 0 < Fintype.card S.ClauseId) (size : Fintype.card S.ClauseId ≤ M)
    (hb : 0 < b) (good : yes → ∃ v, ∀ r, (S.formula r).holds v = true)
    (bad : ¬ yes → ∀ v, Fintype.card S.ClauseId ≤ b * ThreeCNF.unsatCount S.formula v)
    (l : ℕ) :
    let trials := Coins.rounds b l
    let bits := trials * Coins.bits (Fintype.card S.ClauseId)
    let A := S.clauseVerifier b l
    bits ≤ trials * Coins.bits M ∧
      (∀ s, (A.plan S.formula s).cost ≤ 3 * trials) ∧
      (yes → ∃ v, ∀ s, A.verifier.accept S.formula s v = true) ∧
      (¬ yes → ∀ v, 2^l * A.verifier.accepted S.formula v ≤ 2^bits) := by
  refine ⟨Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow (size.trans (Coins.enough M))),
    Coins.clauses_cost _ _ _ _, ?_, fun h => Coins.clauses_sound _ _ pos hb (bad h) l⟩
  intro h
  obtain ⟨v, ok⟩ := good h
  exact ⟨v, Coins.clauses_perfect _ _ b l v ok⟩

end Stage

def clauseDen := 1081344 * thresholdDen

theorem circuit_clause_check {σ : GateSpecification Bool Bool} {m : ℕ}
    (C : CircuitSAT.Problem σ m) (l : ℕ) :
    let S := compile recursiveFamily C
    let trials := Coins.rounds clauseDen l
    let bits := trials * Coins.bits (Fintype.card S.ClauseId)
    let A := S.clauseVerifier clauseDen l
    bits ≤ trials * Coins.bits
      (edgeCoefficient * (m+1)^(Coins.bits growth + 1) * Stage.rowFactor 512) ∧
      (∀ s, (A.plan S.formula s).cost ≤ 3 * trials) ∧
      (C.Sat → ∃ v, ∀ s, A.verifier.accept S.formula s v = true) ∧
      (¬ C.Sat → ∀ v, 2^l * A.verifier.accepted S.formula v ≤ 2^bits) := by
  obtain ⟨pos, rows, _, good, bad⟩ := circuit_formula C
  exact (compile recursiveFamily C).clause_check pos rows (Nat.mul_pos (by decide) threshold_pos)
    good bad l

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
