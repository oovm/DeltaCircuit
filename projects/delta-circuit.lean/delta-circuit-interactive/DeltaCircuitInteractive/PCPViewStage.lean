import DeltaCircuitInteractive.PCPViewNumbered
import DeltaCircuitInteractive.PCPViewPolynomial

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset Cloud Cloud.Expansion

/-- A round carries its own edge addresses. The vertex and edge types
can change between rounds, while the alphabet stays fixed. -/
structure Stage where
  V : Type
  R : Type
  [vertices : Fintype V]
  [edges : Fintype R]
  [vertexEq : DecidableEq V]
  [edgeEq : DecidableEq R]
  graph : Instance V R 512
  index : R ≃ Fin (Fintype.card R)

attribute [instance] Stage.vertices Stage.edges Stage.vertexEq Stage.edgeEq

namespace Stage

def reduce {V R : Type} [Fintype V] [Fintype R] [DecidableEq V] [DecidableEq R]
    {m q : ℕ} (E : Instance V R q) (e : R ≃ Fin m) : Stage :=
  letI : DecidableEq (Tapes R q) := (Coins.tapeIndex e q).decidableEq
  { V := Vertex V R q
    R := Link R q
    graph := shrink E
    index := linkIndex e q }

def advanceBy (S : Stage) (p : Generator) (t : ℕ) : Stage :=
  let G := numberedGraph p S.graph (portIndex S.index)
  reduce (power (lazyWalk G) (flip 17) t) (checkIndex (portIndex S.index) 68 t)

theorem advance_size (S : Stage) (p : Generator) (t : ℕ) :
    Fintype.card (S.advanceBy p t).R = Fintype.card S.R * expansionFactor 512 t :=
  round_size (R := S.R) 512 t

theorem advance_spec (S : Stage) {p : Generator} (hp : Valid p) {t : ℕ} (ht : 0 < t) :
    let F := (S.advanceBy p t).graph
    (Sat F ↔ Sat S.graph) ∧ ∀ a b, Far S.graph a b →
      Far F (min ((t+1)*a) (b*1088)) (1728*(b*1088*loss 512 68 8)) :=
  compileRound_spec hp S.graph S.index ht

def run (S : Stage) (p : Generator) : ℕ → Stage
  | 0 => S
  | i+1 => (S.run p i).advanceBy p (2*thresholdDen)

theorem run_size (S : Stage) (p : Generator) (i : ℕ) :
    Fintype.card (S.run p i).R = Fintype.card S.R * growth^i := by
  induction i with
  | zero => rw [pow_zero, Nat.mul_one]; rfl
  | succ i ih =>
    rw [pow_succ, ← Nat.mul_assoc, ← ih]
    rw [run]
    exact (S.run p i).advance_size p (2*thresholdDen)

theorem run_spec (S : Stage) {p : Generator} (hp : Valid p) (i : ℕ) :
    let F := (S.run p i).graph
    (Sat F ↔ Sat S.graph) ∧ ∀ a b, Far S.graph a (thresholdDen*b) →
      Far F (min (2^i*a) b) (thresholdDen*b) := by
  induction i with
  | zero =>
    refine ⟨Iff.rfl, fun a b far label => ?_⟩
    rw [pow_zero, one_mul]
    exact (Nat.mul_le_mul_right _ (min_le_left a b)).trans (far label)
  | succ i ih =>
    rw [run]
    obtain ⟨sat, gap⟩ := (S.run p i).advance_spec hp
      (Nat.mul_pos (by decide : 0 < 2) threshold_pos)
    refine ⟨sat.trans ih.1, fun a b far => ?_⟩
    have capped : min (2 * min (2^i*a) b) b = min (2^(i+1)*a) b := by
      rw [pow_succ', Nat.mul_assoc]
      omega
    rw [← capped]
    exact pay (q := 512) _ (gap _ _ (ih.2 a b far))

theorem amplify (S : Stage) {p : Generator} (hp : Valid p) {b : ℕ} (hb : 0 < b) :
    let F := S.run p (Coins.bits b)
    Fintype.card F.R ≤ Fintype.card S.R * (2*b)^Coins.bits growth ∧
      (Sat F.graph ↔ Sat S.graph) ∧ (Far S.graph 1 b → Far F.graph 1 thresholdDen) := by
  obtain ⟨sat, gap⟩ := S.run_spec hp (Coins.bits b)
  refine ⟨(S.run_size p _).trans_le (Nat.mul_le_mul_left _ (logarithmic_growth growth hb)),
    sat, fun h label => ?_⟩
  have source : Far S.graph 1 (thresholdDen*b) := fun a =>
    (h a).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ threshold_pos))
  have bound := gap 1 b source label
  rw [Nat.mul_one, min_eq_right (Coins.enough b)] at bound
  apply Nat.le_of_mul_le_mul_left _ hb
  rw [Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm b thresholdDen]
  exact bound

end Stage

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
