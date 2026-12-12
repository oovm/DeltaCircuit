import DeltaCircuitInteractive.PCPPathScore
import DeltaCircuitInteractive.PCPFGLSSGap

namespace DeltaCircuit.Interactive.PCP.Verifier

open scoped Classical

variable {X A R : Type} {q : ℕ} (V : Verifier X A R q)

/-- The conflict graph has one vertex per realizable accepting transcript. -/
noncomputable def pathGraph (x : X) : SimpleGraph (FGLSS.Vertex (V.paths x)) :=
  FGLSS.graph (V.paths x)

variable [Fintype R]

theorem accepted_le_indepNum (x : X) (w : A → Bool) :
    V.accepted x w ≤ (V.pathGraph x).indepNum := by
  rw [← V.path_score]
  exact FGLSS.score_le_indepNum _ _

theorem path_optimum (x : X) :
    ∃ w, V.accepted x w = (V.pathGraph x).indepNum := by
  simpa only [V.path_score, pathGraph] using FGLSS.optimum (V.paths x)

theorem path_graph_gap (yes no : X → Prop) (c s : ℕ) :
    (V.Complete yes c ∧ V.Sound no s) ↔
      (∀ x, yes x → c ≤ (V.pathGraph x).indepNum) ∧
      (∀ x, no x → (V.pathGraph x).indepNum ≤ s) :=
  V.gap_of_optimum _ V.accepted_le_indepNum V.path_optimum yes no c s

/-- In the complementary consistency graph the same objective is clique size. -/
theorem clique_gap (yes no : X → Prop) (c s : ℕ) :
    (V.Complete yes c ∧ V.Sound no s) ↔
      (∀ x, yes x → c ≤ (V.pathGraph x)ᶜ.cliqueNum) ∧
      (∀ x, no x → (V.pathGraph x)ᶜ.cliqueNum ≤ s) := by
  simpa only [SimpleGraph.cliqueNum_compl] using V.path_graph_gap yes no c s

/-- Size accounting only: the bound on tapes may come from a logarithmic
randomness budget. It does not give an algorithm for producing the graph. -/
theorem path_size_of_tapes (x : X) (n d b : ℕ) (tapes : Fintype.card R ≤ b * n^d) :
    Fintype.card (FGLSS.Vertex (V.paths x)) ≤ (b * 2^q) * n^d := by
  refine (V.path_vertex_bound x).trans ?_
  rw [mul_right_comm b]
  exact Nat.mul_le_mul_right _ tapes

end DeltaCircuit.Interactive.PCP.Verifier
