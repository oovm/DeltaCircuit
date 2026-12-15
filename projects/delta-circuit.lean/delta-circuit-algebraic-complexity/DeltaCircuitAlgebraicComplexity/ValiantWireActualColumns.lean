import DeltaCircuitAlgebraicComplexity.ValiantWireColumnSelection
import DeltaCircuitAlgebraicComplexity.ValiantWireBlockReadout
import DeltaCircuitAlgebraicComplexity.ValiantWireSwapGap

/-! Actual columns of the original summands, read on one common cut.
The column addresses may depend on the summand. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

open Columns Module

def readColumn (d : Ends E Bool) (f : Table E K w) (y : Input E w) : Table E K w :=
  fun x => f (splice d x y)

def columnFamily (d : Ends E Bool) (o : Input E w) (a : I → Ends E Bool)
    (u v : I → Table E K w) (i : I) :=
  Set.range (readColumn d (piece (a i) o (u i) (v i)))

theorem portion_rank_le_pool (S : Finset I) (d : Ends E Bool) :
    cutRank d (portion S o a u v) ≤ finrank K (pool K (columnFamily d o a u v) S) := by
  rw [cutRank,Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  rintro _ ⟨y,rfl⟩
  have eq : readColumn d (portion S o a u v) y =
      ∑ i ∈ S, readColumn d (piece (a i) o (u i) (v i)) y := by
    funext x
    simp only [readColumn,portion,Finset.sum_apply]
  change readColumn d (portion S o a u v) y ∈ _
  rw [eq]
  exact Submodule.sum_mem _ fun i hi => inside hi ⟨y,rfl⟩

theorem Least.portion_gap (h : Least m o a u v) (S : Finset I) :
    agree K - portion S o a u v ∈ outside S o a u v (fun _ => false) := by
  have eq : agree K = ∑ i, piece (a i) o (u i) (v i) := by
    funext z
    rw [Finset.sum_apply,h.total]
  rw [eq,← sum_sdiff (subset_univ S),portion,add_sub_cancel_right]
  exact ⟨v,rfl⟩

theorem Least.enough_columns (h : Least m o a u v) (d : Ends E Bool)
    (wide : m ≤ crossings d) : Enough K (columnFamily d o a u v) := by
  intro S
  have lb := h.residual S _ (h.portion_gap S) d wide
  rw [sub_sub_cancel] at lb
  exact lb.trans (portion_rank_le_pool S d)

theorem Preferred.strict_columns (h : Preferred cost m o a u v) (S : Finset I)
    (d : Ends E Bool) (wide : m ≤ crossings d)
    (less : S.card * cost d < ∑ i ∈ S, cost (a i)) :
    S.card < finrank K (pool K (columnFamily d o a u v) S) := by
  have lb := h.strict_residual S _ (h.toLeast.portion_gap S) d wide less
  rw [sub_sub_cancel] at lb
  exact lb.trans_le (portion_rank_le_pool S d)

theorem Least.independent_columns (h : Least m o a u v) (d : Ends E Bool)
    (wide : m ≤ crossings d) :
    ∃ y : I → Input E w,
      LinearIndependent K (fun i => readColumn d (piece (a i) o (u i) (v i)) (y i)) := by
  obtain ⟨c,mem,ind⟩ := (h.enough_columns d wide).select
  choose y eq using mem
  exact ⟨y,(funext eq).symm ▸ ind⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
