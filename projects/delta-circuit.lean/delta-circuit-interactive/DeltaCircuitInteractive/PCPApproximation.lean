import DeltaCircuitInteractive.PCPRepetitionGraph
import DeltaCircuitInteractive.PCPGapRatio
import DeltaCircuitInteractive.PCPAdjacency

namespace DeltaCircuit.Interactive.PCP

/-- The algorithm receives only the Boolean matrix. Its guarantee is
independent of the verifier, the original input, and the vertex ordering. -/
def MatrixApprox (k : ℕ) (estimate : List (List Bool) → ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (vs : List V),
    vs.Nodup → (∀ v, v ∈ vs) →
    ∀ adj : V → V → Bool, (∀ u v, adj u v = true ↔ G.Adj u v) →
      let m := estimate (vs.map fun u => vs.map (adj u))
      m ≤ G.indepNum ∧ G.indepNum ≤ k * m

namespace Strategy

variable {X A R : Type} [DecidableEq A] {q k : ℕ}
  (P : Strategy X A R q) {estimate : List (List Bool) → ℕ}

theorem matrix_approx [Fintype R] (alg : MatrixApprox k estimate)
    (rs : List R) (nd : rs.Nodup) (full : ∀ r, r ∈ rs) (x : X) :
    estimate (P.matrix x rs) ≤ (P.graph x).indepNum ∧
      (P.graph x).indepNum ≤ k * estimate (P.matrix x rs) :=
  alg (P.graph x) (P.nodes x rs) (P.nodes_nodup x nd)
    (fun v => (P.nodes_iff x rs v).mpr (full _))
    (fun u v => clash u.2.val v.2.val) (fun _ _ => Iff.rfl)

def distinguish (estimate : List (List Bool) → ℕ) (rs : List R) (cut : ℕ) (x : X) : Bool :=
  decide (cut < estimate (P.matrix x rs))

theorem distinguish_gap [Fintype R] (alg : MatrixApprox k estimate)
    (rs : List R) (nd : rs.Nodup) (full : ∀ r, r ∈ rs)
    {yes no : X → Prop} {c s : ℕ}
    (hc : P.verifier.Complete yes c) (hs : P.verifier.Sound no s) (sep : k * s < c) :
    (∀ x, yes x → P.distinguish estimate rs s x = true) ∧
      (∀ x, no x → P.distinguish estimate rs s x = false) := by
  obtain ⟨big, small⟩ := (P.graph_gap yes no c s).mp ⟨hc, hs⟩
  constructor
  · intro x hx
    apply decide_eq_true
    by_contra! le
    exact sep.not_ge ((big x hx).trans
      ((P.matrix_approx alg rs nd full x).2.trans (Nat.mul_le_mul_left k le)))
  · intro x hx
    exact decide_eq_false (not_lt.mpr ((P.matrix_approx alg rs nd full x).1.trans (small x hx)))

theorem amplified_decision [Fintype R] (alg : MatrixApprox k estimate)
    {yes no : X → Prop} {c s a b : ℕ} (gap : a < b) (positive : 0 < c) (ratio : b*s ≤ a*c)
    (hc : P.verifier.Complete yes c) (hs : P.verifier.Sound no s)
    (rs : List (Fin (a*k+1) → R)) (nd : rs.Nodup) (full : ∀ r, r ∈ rs) :
    let test := (P.amplify (a*k+1)).distinguish estimate rs (s^(a*k+1))
    (∀ x, yes x → test x = true) ∧ (∀ x, no x → test x = false) := by
  obtain ⟨hc', hs'⟩ := (P.amplify_gap (Nat.succ_ne_zero (a*k)) yes no c s).mpr ⟨hc, hs⟩
  exact (P.amplify _).distinguish_gap alg rs nd full hc' hs' (amplify_ratio gap positive ratio k)

end Strategy

end DeltaCircuit.Interactive.PCP
