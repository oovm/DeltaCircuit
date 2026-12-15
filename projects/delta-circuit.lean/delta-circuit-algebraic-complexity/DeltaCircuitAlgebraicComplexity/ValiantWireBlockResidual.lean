import DeltaCircuitAlgebraicComplexity.ValiantWireBlockReadout

/-! Affine combinations of matching slices and arbitrary off-diagonal
corrections must still pay for the whole selected set on every wide cut. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

variable {T : Type} [Fintype T]

def combineBlock (J : Set E) (s : T → Input E w) (d : T → K) (F : Table E K w) :=
  ∑ t, d t • reinsert J (s t) F

theorem Least.combined_gap (h : Least m o a u v) (S : Finset I) (J : Set E)
    (side : I → Bool) (locality : ∀ i ∉ S, readsBlock J (a i) (side i))
    (s : T → Input E w) (d : T → K) :
    (∑ t, d t * onBlock K J (s t)) • agree K -
      combineBlock J s d (portion S o a u v) ∈ outside S o a u v side := by
  rw [sum_smul,combineBlock,← sum_sub_distrib]
  refine Submodule.sum_mem _ fun t _ => ?_
  rw [mul_smul,← smul_sub]
  exact Submodule.smul_mem _ _ (h.install_gap S J side locality (s t))

theorem Least.block_residual (h : Least m o a u v) (S : Finset I) (J : Set E)
    (side : I → Bool) (locality : ∀ i ∉ S, readsBlock J (a i) (side i))
    (s : T → Input E w) (d : T → K) (norm : ∑ t, d t * onBlock K J (s t) = 1)
    {G : Table E K w} (extra : G ∈ outside S o a u v side)
    (c : Ends E Bool) (wide : m ≤ crossings c) :
    S.card ≤ cutRank c (combineBlock J s d (portion S o a u v) - G) := by
  have gap := h.combined_gap S J side locality s d
  rw [norm,one_smul] at gap
  have lo := h.residual S side ((outside S o a u v side).add_mem gap extra) c wide
  rwa [← sub_sub,sub_sub_cancel] at lo

/-- No other terms are required to have the same cut as each other
or as the terms in S. -/
theorem Least.slice_residual (h : Least m o a u v) (S : Finset I) (J : Set E)
    (side : I → Bool) (locality : ∀ i ∉ S, readsBlock J (a i) (side i))
    (s : Input E w) (matchJ : ∀ e ∈ J, s.1 e = s.2 e)
    (c : Ends E Bool) (wide : m ≤ crossings c) :
    S.card ≤ cutRank c (reinsert J s (portion S o a u v)) := by
  have gap := h.install_gap S J side locality s
  rw [show onBlock K J s = 1 from if_pos matchJ,one_smul] at gap
  simpa only [sub_sub_cancel] using h.residual S side gap c wide

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
