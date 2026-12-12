import DeltaCircuitInteractive.PCPViewStage
import DeltaCircuitInteractive.PCPViewVerification

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset Cloud Cloud.Expansion

variable {σ : GateSpecification Bool Bool} {m : ℕ}

def start (C : CircuitSAT.Problem σ m) : Stage :=
  Stage.reduce C.initial finProdFinEquiv

def compile (p : Generator) (C : CircuitSAT.Problem σ m) : Stage :=
  (start C).run p (Coins.bits (1728*((m+1)*3)))

theorem compile_spec {p : Generator} (hp : Valid p) (C : CircuitSAT.Problem σ m) :
    let S := compile p C
    0 < Fintype.card S.R ∧
      Fintype.card S.R ≤ edgeCoefficient * (m+1)^(Coins.bits growth + 1) ∧
      (Sat S.graph ↔ C.Sat) ∧ (¬ C.Sat → Far S.graph 1 thresholdDen) := by
  have init : 0 < Fintype.card (Link (CircuitSAT.Problem.Check m) 8) := by
    rw [link_count, C.initial_size.2]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (by decide))
      (pow_pos (by decide) _)) (by decide)
  have bpos := Nat.mul_pos (by decide : 0 < 1728)
    (Nat.mul_pos (Nat.succ_pos m) (by decide : 0 < 3))
  obtain ⟨size, sat, gap⟩ := (start C).amplify hp bpos
  refine ⟨?_, size_bound (m := m) (D := Coins.bits growth) size,
    sat.trans ((shrink_iff C.initial).trans C.initial_iff),
    fun bad => gap (shrink_far C.initial (C.initial_far bad))⟩
  rw [compile, Stage.run_size]
  exact Nat.mul_pos init (pow_pos growth_pos _)

/-- The coins and proof queries refer to the edge order computed by the
reduction. No ordering or satisfying labeling is supplied by the caller. -/
theorem compile_verification {p : Generator} (hp : Valid p) (C : CircuitSAT.Problem σ m) :
    let S := compile p C
    let E := restrictEdges S.graph
    Fintype.card (Address ↥(used S.graph) S.R 512) ≤
      edgeCoefficient * (m+1)^(Coins.bits growth + 1) * (2 * 2^512 + 2^(512*512)) ∧
    ∀ l : ℕ,
      let repeats := Coins.rounds (192*thresholdDen) l
      let coins := repeats * Coins.bits (Coins.tapeSize (Fintype.card S.R) 512)
      let A := Coins.graph ↥(used S.graph) S.index 512 thresholdDen l
      coins ≤ repeats * (Coins.bits edgeCoefficient +
        (Coins.bits growth + 1) * Coins.bits (m+1) + Coins.overhead 512) ∧
      (∀ s, (A.plan E s).cost ≤ 9 * repeats) ∧
      (C.Sat → ∃ w, ∀ s, A.verifier.accept E s w = true) ∧
      (¬ C.Sat → ∀ w, 2^l * A.verifier.accepted E w ≤ 2^coins) := by
  obtain ⟨pos, size, sat, gap⟩ := compile_spec hp C
  have spec := verify_restricted (compile p C).graph threshold_pos pos size sat.mpr gap
  exact ⟨spec.1, spec.2 (compile p C).index⟩

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
