import DeltaCircuitInteractive.PCPWalkChecks

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk

open Finset Cloud

variable {P : Type} {d e q : ℕ}

/-- The same assignment is used at both marked steps. -/
def failed (G : Regular P d q) (a : P → Fin q) (p : P × Fin d) :=
  !(G.graph p).passes a

variable [Fintype P]

theorem failed_weight (G : Regular P d q) (a : P → Fin q) :
    weight (failed G a) = violated G.graph a := rfl

theorem prepared_mixing {V R : Type} [Fintype V] [Fintype R] [NeZero q] (E : Instance V R q) :
    ∃ H : Regular (Port R) 68 q, Reversible H (flip 17) ∧ Holds H 34 ∧ CutBound H.step 8 ∧
      (Sat H.graph ↔ Sat E) ∧ (∀ a, ∃ b, violated E b ≤ 8 * violated H.graph a) ∧
      (∀ u v, Far E u v → Far H.graph u (v*1088)) ∧
      ∀ (a : Port R → Fin q) (t : ℕ),
        let m := violated H.graph a
        let n := Fintype.card (Port R)
        4734976^t * sqGap (n * joint H (failed H a) (failed H a) t) (m * (68^t * m)) ≤
          4734975^t * (68^t)^2 * (m * (n * 68 - m))^2 := by
  obtain ⟨G, _, exp, rev, sat, decode, gap⟩ := prepared E
  refine ⟨lazyWalk G, rev, lazy_holds G, exp, sat, decode, gap, ?_⟩
  intro a t
  have bound := mixing_checks (lazyWalk G) (by decide) (by decide : 0 < 8) rfl
    (lazy_holds G) exp (failed (lazyWalk G) a) (failed (lazyWalk G) a) t
  rw [failed_weight, Nat.mul_assoc _ (violated _ _ * _) (violated _ _ * _)] at bound
  dsimp only
  rw [sq (violated _ _ * _)]
  exact bound

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk
