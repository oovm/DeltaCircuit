import DeltaCircuitInteractive.PCPCircuitSAT
import Mathlib.Algebra.BigOperators.Fin

namespace DeltaCircuit.Interactive.PCP

theorem Verifier.accepted_all_iff {X A R : Type} [Fintype R] {q : ℕ}
    (V : Verifier X A R q) (x : X) (w : A → Bool) :
    V.accepted x w = Fintype.card R ↔ ∀ r, V.accept x r w = true := by
  have part := V.partition x w
  have eq : V.accepted x w = Fintype.card R ↔ V.rejected x w = 0 := by omega
  rw [eq, Verifier.rejected, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp

namespace CircuitSAT.Problem

variable {σ : GateSpecification Bool Bool} {m : ℕ} (C : Problem σ m)

theorem full_score_iff (w : ℕ → Bool) :
    (checker σ m).verifier.accepted C w = m+1 ↔ C.dag.Consistent w ∧ w C.output = true := by
  simpa only [Fintype.card_fin, C.perfect_iff] using
    (checker σ m).verifier.accepted_all_iff C w

theorem complete (σ : GateSpecification Bool Bool) (m : ℕ) :
    (checker σ m).verifier.Complete Sat (m+1) := by
  intro D sat
  obtain ⟨w, good⟩ := D.sat_iff.mp sat
  exact ⟨w, ((D.full_score_iff w).mpr good).ge⟩

theorem sound (σ : GateSpecification Bool Bool) (m : ℕ) :
    (checker σ m).verifier.Sound (fun D => ¬ D.Sat) m := by
  intro D unsat w
  have upper := (checker σ m).verifier.partition D w
  rw [Fintype.card_fin] at upper
  have ne : (checker σ m).verifier.accepted D w ≠ m+1 :=
    fun eq => unsat (D.sat_iff.mpr ⟨w, (D.full_score_iff w).mp eq⟩)
  omega

/-- A real run of the DAG always satisfies every gate check. For a no
instance the only remaining test, on the selected output, must fail. -/
theorem no_exact (unsat : ¬ C.Sat) :
    ∃ w, (checker σ m).verifier.accepted C w = m ∧
      (checker σ m).verifier.rejected C w = 1 := by
  obtain ⟨y, dy, run⟩ := C.dag.exists_dualCompiled (fun _ => false) (fun _ => σ.zeroDelta)
  obtain ⟨w, _, _, gates⟩ := valueProjectionSound C.dag _ _ y dy run
  have miss : w C.output = false :=
    Bool.eq_false_iff.mpr fun hit => unsat (C.sat_iff.mpr ⟨w, gates, hit⟩)
  have one : (checker σ m).verifier.rejected C w = 1 := by
    rw [Verifier.rejected, Fin.sum_univ_succ, C.check_output, miss]
    simp [(C.all_gates w).mpr gates]
  have part := (checker σ m).verifier.partition C w
  rw [Fintype.card_fin, one] at part
  exact ⟨w, Nat.add_right_cancel part, one⟩

end CircuitSAT.Problem

end DeltaCircuit.Interactive.PCP
