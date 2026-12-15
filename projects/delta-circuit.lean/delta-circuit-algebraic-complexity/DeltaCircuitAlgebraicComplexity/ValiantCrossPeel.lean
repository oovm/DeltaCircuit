import DeltaCircuitAlgebraicComplexity.ValiantCrossReadTriple

/-! Use opposite positions of a chosen letter to control both residual actions on the same slice. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S Z J : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [DecidableEq I] [Fintype Z] [Fintype J]

namespace Residue

def keep (w : Z → K) (a : Z → I) (t : I) : Z → K :=
  fun z => if a z = t then w z else 0

def quiet (X : Residue K I Q R S) (w : Z → K) (a b c : Z → I) : Prop :=
  (∑ z, w z • word X.L (a z) (b z) (c z)) = 0 ∧
  (∑ z, w z • word X.N (a z) (b z) (c z)) = 0

/-- Put the selected letter last and first in two tests of the same
array. This controls both actions of the remaining ordered pair. -/
theorem peel (X : Residue K I Q R S) (w : Z → K) (a b c : J → I)
    (i j k : Z → J) (t : I) (hb : ∀ z, b (j z) ≠ t) (hc : ∀ z, c (k z) ≠ t)
    (u : X.quiet w (b ∘ j) (c ∘ k) (a ∘ i)) (v : X.quiet w (a ∘ i) (b ∘ j) (c ∘ k)) :
    (∑ z, keep w (a ∘ i) t z • (X.L (b (j z)) * X.L (c (k z)))).rank ≤
      3 * (Fintype.card J * X.slack) ∧
    (∑ z, keep w (a ∘ i) t z • (X.N (b (j z)) * X.N (c (k z)))).rank ≤
      3 * (Fintype.card J * X.slack) := by
  have l := X.triple w b c a j k i t
  have r := X.triple w a b c i j k t
  simp only [quiet,Function.comp_apply] at u v
  rw [u.1,u.2,rank_zero,zero_add,zero_add] at l
  rw [v.1,v.2,rank_zero,zero_add,zero_add] at r
  constructor
  · refine le_trans (le_of_eq (congrArg Matrix.rank (Finset.sum_congr rfl ?_))) l
    intro z _
    by_cases h : a (i z) = t <;> simp [keep,response,hit,h,hb z,hc z]
  · refine le_trans (le_of_eq (congrArg Matrix.rank (Finset.sum_congr rfl ?_))) r
    intro z _
    by_cases h : a (i z) = t <;> simp [keep,response,hit,h,hb z,hc z]

theorem peel_again (X : Residue K I Q R S) (w : Z → K) (b c : J → I)
    (j k : Z → J) (t : I) (hc : ∀ z, c (k z) ≠ t)
    (u : (∑ z, w z • (X.L (c (k z)) * X.L (b (j z)))).rank ≤ 3 * (Fintype.card J * X.slack))
    (v : (∑ z, w z • (X.N (c (k z)) * X.N (b (j z)))).rank ≤ 3 * (Fintype.card J * X.slack))
    (p : (∑ z, w z • (X.L (b (j z)) * X.L (c (k z)))).rank ≤ 3 * (Fintype.card J * X.slack))
    (q : (∑ z, w z • (X.N (b (j z)) * X.N (c (k z)))).rank ≤ 3 * (Fintype.card J * X.slack)) :
    (∑ z, keep w (b ∘ j) t z • X.L (c (k z))).rank ≤ 8 * (Fintype.card J * X.slack) ∧
    (∑ z, keep w (b ∘ j) t z • X.N (c (k z))).rank ≤ 8 * (Fintype.card J * X.slack) := by
  have l := (X.pair w c b k j t).trans
    ((Nat.add_le_add_right (Nat.add_le_add u v) _).trans (show
      3 * (Fintype.card J * X.slack) + 3 * (Fintype.card J * X.slack) +
        2 * (Fintype.card J * X.slack) ≤ 8 * (Fintype.card J * X.slack) by omega))
  have r := (X.pair w b c j k t).trans
    ((Nat.add_le_add_right (Nat.add_le_add p q) _).trans (show
      3 * (Fintype.card J * X.slack) + 3 * (Fintype.card J * X.slack) +
        2 * (Fintype.card J * X.slack) ≤ 8 * (Fintype.card J * X.slack) by omega))
  constructor
  · refine le_trans (le_of_eq (congrArg Matrix.rank (Finset.sum_congr rfl ?_))) l
    intro z _
    by_cases h : b (j z) = t <;> simp [keep,hit,h,hc z]
  · refine le_trans (le_of_eq (congrArg Matrix.rank (Finset.sum_congr rfl ?_))) r
    intro z _
    by_cases h : b (j z) = t <;> simp [keep,hit,h,hc z]

end Residue

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
