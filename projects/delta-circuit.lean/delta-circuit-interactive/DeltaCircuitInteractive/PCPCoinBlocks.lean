import DeltaCircuitInteractive.PCPFairGap
import DeltaCircuitInteractive.PCPGapRatio

namespace DeltaCircuit.Interactive.PCP.Coins

open BLR Hadamard.Alphabet Finset

variable {X A R : Type} {q m : ℕ}

/-- Consecutive blocks of r bits, including the empty tape when r = 0. -/
def blocks (t r : ℕ) : Cube (t*r) ≃ (Fin t → Cube r) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.curry (Fin t) (Fin r) Bool)

variable (P : Strategy X A R q) (e : R ≃ Fin m)

def run (t : ℕ) : Strategy X A (Cube (t * bits m)) (q*t) :=
  ((sample P e).amplify t).onTapes (blocks t (bits m))

theorem run_accept (t : ℕ) (x : X) (s : Cube (t * bits m)) (w : A → Bool) :
    (run P e t).verifier.accept x s w = true ↔
      ∀ i, (sample P e).verifier.accept x (blocks t (bits m) s i) w = true :=
  (sample P e).amplify_accept t x _ w

theorem run_perfect (t : ℕ) (x : X) (w : A → Bool)
    (ok : ∀ r, P.verifier.accept x r w = true) :
    ∀ s, (run P e t).verifier.accept x s w = true :=
  fun s => (run_accept P e t x s w).mpr fun _ => (perfect P e x w).mpr ok _

theorem run_score (t : ℕ) (x : X) (w : A → Bool) :
    (run P e t).verifier.accepted x w = (sample P e).verifier.accepted x w ^ t := by
  rw [← Strategy.amplify_accepted, Verifier.accepted, Verifier.accepted]
  exact Equiv.sum_comp (blocks t (bits m))
    (fun rs => if ((sample P e).amplify t).verifier.accept x rs w then 1 else 0)

theorem run_cost (t : ℕ) (x : X) (s : Cube (t * bits m)) :
    ((run P e t).plan x s).cost ≤ q * t := (run P e t).bound x s

end DeltaCircuit.Interactive.PCP.Coins
