import DeltaCircuitInteractive.PCPApproximation
import DeltaCircuitInteractive.PCPGraphCost
import Mathlib.Algebra.BigOperators.Fin

namespace DeltaCircuit.Interactive.PCP

/-- Decode the digits of the tape index, including the unique empty tuple. -/
def tuples (m t : ℕ) : List (Fin t → Fin m) :=
  (List.finRange (m^t)).map finFunctionFinEquiv.symm

theorem tuples_nodup (m t : ℕ) : (tuples m t).Nodup :=
  (List.nodup_finRange _).map finFunctionFinEquiv.symm.injective

theorem tuples_full {m t : ℕ} (rs : Fin t → Fin m) : rs ∈ tuples m t :=
  List.mem_map.mpr ⟨finFunctionFinEquiv rs, List.mem_finRange _, finFunctionFinEquiv.symm_apply_apply _⟩

theorem tuples_length (m t : ℕ) : (tuples m t).length = m^t := by
  rw [tuples, List.length_map, List.length_finRange]

namespace Strategy

variable {X A : Type} [DecidableEq A] {q k m : ℕ} (P : Strategy X A (Fin m) q)

def matrixDecision (estimate : List (List Bool) → ℕ) (s t : ℕ) : X → Bool :=
  (P.amplify t).distinguish estimate (tuples m t) (s^t)

theorem matrixDecision_correct {estimate : List (List Bool) → ℕ} (alg : MatrixApprox k estimate)
    {yes no : X → Prop} {c s a b : ℕ} (gap : a < b) (positive : 0 < c) (ratio : b*s ≤ a*c)
    (hc : P.verifier.Complete yes c) (hs : P.verifier.Sound no s) :
    (∀ x, yes x → P.matrixDecision estimate s (a*k+1) x = true) ∧
      (∀ x, no x → P.matrixDecision estimate s (a*k+1) x = false) :=
  P.amplified_decision alg gap positive ratio hc hs _ (tuples_nodup _ _) tuples_full

theorem repeated_matrix_size (t : ℕ) (x : X) :
    ((P.amplify t).matrix x (tuples m t)).length ≤ (m * 2^q)^t := by
  rw [((P.amplify t).matrix_shape x _).1]
  refine ((P.amplify t).nodes_length x _).trans ?_
  rw [tuples_length, mul_pow, pow_mul]

theorem repeated_checks (t : ℕ) (x : X) :
    let N := (m * 2^q)^t
    (P.amplify t).filterChecks x (tuples m t) + (P.amplify t).matrixChecks x (tuples m t) ≤
      (N + N^2) * (q*t)^2 := by
  apply (P.amplify t).comparison_bound
  rw [tuples_length, mul_pow, pow_mul]

end Strategy

end DeltaCircuit.Interactive.PCP
