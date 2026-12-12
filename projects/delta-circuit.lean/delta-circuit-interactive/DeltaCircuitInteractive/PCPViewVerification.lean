import DeltaCircuitInteractive.PCPViewSupport
import DeltaCircuitInteractive.PCPCoinGraph

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset Cloud

variable {P : Type} {d q t : ℕ}

variable {V R : Type} [Fintype V] [Fintype R]

/-- The five bounds refer to the same instance and the same verification
strategy. An edge numbering is supplied, not computed by this theorem. -/
def Verification (F : Instance V R q) (yes : Prop) (b C n e : ℕ) : Prop :=
  Fintype.card (Address V R q) ≤ C * n^e * (2 * 2^q + 2^(q*q)) ∧
  ∀ (index : R ≃ Fin (Fintype.card R)) (l : ℕ),
    let repeats := Coins.rounds (192*b) l
    let coins := repeats * Coins.bits (Coins.tapeSize (Fintype.card R) q)
    let A := Coins.graph V index q b l
    coins ≤ repeats * (Coins.bits C + e * Coins.bits n + Coins.overhead q) ∧
    (∀ s, (A.plan F s).cost ≤ 9 * repeats) ∧
    (yes → ∃ w, ∀ s, A.verifier.accept F s w = true) ∧
    (¬ yes → ∀ w, 2^l * A.verifier.accepted F w ≤ 2^coins)

omit [Fintype V] in
theorem verify_restricted [DecidableEq V] [NeZero q] (E : Instance V R q)
    {yes : Prop} {b C n e : ℕ} (hb : 0 < b) (nonempty : 0 < Fintype.card R)
    (bound : Fintype.card R ≤ C*n^e) (complete : yes → Sat E) (sound : ¬ yes → Far E 1 b) :
    Verification (restrictEdges E) yes b C n e := by
  refine ⟨(restricted_proof_size E).trans (Nat.mul_le_mul_right _ bound), ?_⟩
  intro index l
  refine ⟨Coins.graph_budget bound q b l, Coins.graph_cost index _ b l, ?_, ?_⟩
  · exact fun h => Coins.graph_complete index _ ((restrict_iff E).mpr (complete h)) b l
  · exact fun h => Coins.graph_sound index nonempty hb _ (restrict_far E (sound h)) l

/-- This packages the finite resource bounds per circuit. The choice of
the expanded graph is still outside the verification strategy. -/
theorem circuit_verification {σ : GateSpecification Bool Bool} {m : ℕ}
    (C : CircuitSAT.Problem σ m) :
    ∃ (X Y : Type) (_fv : Fintype X) (_fr : Fintype Y) (F : Instance X Y 512),
      0 < Fintype.card Y ∧
      Fintype.card Y ≤ edgeCoefficient * (m+1)^(Coins.bits growth + 1) ∧
      (Sat F ↔ C.Sat) ∧ (¬ C.Sat → Far F 1 thresholdDen) ∧
      Verification F C.Sat thresholdDen edgeCoefficient (m+1) (Coins.bits growth + 1) := by
  classical
  obtain ⟨X, Y, fv, fr, E, pos, size, sat, gap⟩ := circuit_gap C
  refine ⟨_, Y, inferInstance, fr, restrictEdges E, pos, size, (restrict_iff E).trans sat,
    fun bad => restrict_far E (gap bad), ?_⟩
  exact verify_restricted E threshold_pos pos size sat.mpr gap

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
