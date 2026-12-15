import DeltaCircuitAlgebraicComplexity.ValiantSpecializeCompact

/-! Exact all-field criteria for the first separation and for both remaining proposed witnesses. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
open MvPolynomial Finset
open scoped Classical

/-- The path is complete for branching programs, so here the condition
is necessary even for separation witnessed by a different family. -/
theorem path_iff :
    Excludes pathTask .formula ↔ ∀ (K : Type) [Field K], VF K ⊂ VBP K := by
  refine ⟨fun h K _ => path_separation K h,fun sep => excludes_iff.mpr ?_⟩
  rintro K field ⟨a,d,h⟩
  apply (Chain.separation_iff K).mp (sep K)
  refine ⟨(Chain.family_in_vbp K).1,a,d,fun n => ?_⟩
  have ok := h n
  rw [path_over] at ok
  exact ok

theorem tree_iff :
    Excludes treeTask (.program .branch) ↔
      ∀ (K : Type) [Field K], Fork.family K Fork.balanced ∉ VBP K := by
  constructor
  · rintro h K field ⟨_,a,d,small⟩
    exact h.reject (K := K) a d (fun n => by rw [tree_over]; exact small n)
  · intro hard
    apply excludes_iff.mpr
    rintro K field ⟨a,d,h⟩
    refine hard K ⟨(Fork.balanced_in_vp K).1,a,d,fun n => ?_⟩
    have ok := h n
    rw [tree_over] at ok
    exact ok

theorem grid_iff :
    Excludes grid (.program .circuit) ↔
      ∀ (K : Type) [Field K], SquareGrid.family K ∉ VP K := by
  constructor
  · rintro h K field ⟨_,a,d,small⟩
    exact h.reject (K := K) a d (fun n => by rw [grid_over]; exact small n)
  · intro hard
    apply excludes_iff.mpr
    rintro K field ⟨a,d,h⟩
    refine hard K ⟨(SquareGrid.in_vnp K).1,a,d,fun n => ?_⟩
    have ok := h n
    rw [grid_over] at ok
    exact ok

end DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
