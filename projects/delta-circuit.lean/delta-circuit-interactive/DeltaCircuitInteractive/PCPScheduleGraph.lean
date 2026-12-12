import DeltaCircuitInteractive.PCPAcceptingLogs
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace DeltaCircuit.Interactive.PCP.Strategy

variable {A X R : Type} [DecidableEq A] {q : ℕ} (P : Strategy X A R q) (x : X)

theorem consistent (v : P.Node x) : clash v.2.val v.2.val = false := by
  obtain ⟨w, eq, _⟩ := P.node_spec x v
  rw [← eq]
  exact no_clash ((P.plan x v.1).play_matches w) ((P.plan x v.1).play_matches w)

def graph : SimpleGraph (P.Node x) where
  Adj u v := clash u.2.val v.2.val = true
  symm := ⟨fun _ _ h => clash_symm h⟩
  loopless := ⟨fun v h => Bool.false_ne_true ((P.consistent x v).symm.trans h)⟩

/-- Merge a list of local answers by marking the addresses that received true. -/
def restore (vs : List (P.Node x)) : A → Bool := table (vs.flatMap fun v => v.2.val)

theorem restore_matches {vs : List (P.Node x)}
    (ind : (P.graph x).IsIndepSet {v | v ∈ vs}) (v : P.Node x) (hv : v ∈ vs) :
    Matches (P.restore x vs) v.2.val := by
  rintro ⟨i, b⟩ hb
  cases b with
  | true => exact decide_eq_true (List.mem_flatMap.mpr ⟨v, hv, hb⟩)
  | false =>
    apply decide_eq_false
    intro hit
    obtain ⟨u, hu, ht⟩ := List.mem_flatMap.mp hit
    have bad : clash u.2.val v.2.val = true :=
      clash_iff.mpr ⟨(i, true), ht, (i, false), hb, rfl, Ne.symm Bool.false_ne_true⟩
    by_cases eq : u = v
    · subst u
      exact Bool.false_ne_true ((P.consistent x v).symm.trans bad)
    · exact ((P.graph x).isIndepSet_iff.mp ind hu hv eq) bad

theorem restore_correct {vs : List (P.Node x)}
    (ind : (P.graph x).IsIndepSet {v | v ∈ vs}) (v : P.Node x) (hv : v ∈ vs) :
    (P.plan x v.1).play (P.restore x vs) = v.2.val ∧
      P.verifier.accept x v.1 (P.restore x vs) = true := by
  have mem := List.mem_toFinset.mp v.2.property
  have logged : v.2.val ∈ (P.plan x v.1).logs := (List.mem_filter.mp mem).1
  have eq := (Schedule.replay logged _).mp (P.restore_matches x ind v hv)
  refine ⟨eq, ?_⟩
  obtain ⟨w, hw, ok⟩ := P.node_spec x v
  change P.read x v.1 (((P.plan x v.1).play (P.restore x vs)).map Prod.snd) = true
  rw [eq, ← hw]
  exact ok

end DeltaCircuit.Interactive.PCP.Strategy
