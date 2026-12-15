import DeltaCircuitAlgebraicComplexity.ValiantWireSwapGap
import DeltaCircuitAlgebraicComplexity.ValiantWireMixedRepairs
import DeltaCircuitAlgebraicComplexity.ValiantWireTraceTest

/-! Grant a new product on a cheaper cut, in addition to every outside
repair. A linear family can even select the cheaper cut after seeing
the requested correction, provided every member fits one slot. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w b : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

open Matrix

def OneMore (cost : Ends E Bool → ℕ) (m : ℕ) (c : Ends E Bool)
    (W : Submodule K (Table E K w)) (F : Table E K w) : Prop :=
  ∃ d : Ends E Bool, m ≤ crossings d ∧ cost d < cost c ∧
    ∃ G ∈ W, cutRank d (F - G) ≤ 1

theorem Preferred.one_more_unit (h : Preferred cost m o a u v)
    (S : Finset I) (c : Ends E Bool) (wc : m ≤ crossings c)
    (same : ∀ i ∈ S, a i = c) (side : I → Bool) (M : Matrix (↥S) (↥S) K)
    (extra : OneMore cost m c (outside S o a u v side) (block S c o u v M)) :
    IsUnit (1 - M) := by
  obtain ⟨d,wd,less,G,mem,low⟩ := extra
  apply mulVec_surjective_iff_isUnit.mp
  apply mulVec_surjective_iff_rank_eq_card.mpr
  refine le_antisymm (rank_le_card_height _) ?_
  rw [Fintype.card_coe]
  by_contra! drop
  have gap := h.swap_gap S c d wc wd same less side M mem drop
  omega

theorem Preferred.extra_zero (h : Preferred cost m o a u v)
    (S : Finset I) (c : Ends E Bool) (wc : m ≤ crossings c)
    (same : ∀ i ∈ S, a i = c) (side : I → Bool)
    (W : Submodule K (Table E K w))
    (room : ∀ F ∈ W, OneMore cost m c (outside S o a u v side) F)
    (L : List (Matrix (↥S) (↥S) K))
    (mem : ∀ M ∈ L, M ∈ simplePart (W.comap (block S c o u v)))
    (long : S.card ≤ L.length) : L.prod = 0 := by
  refine word_zero _ (fun M inW => h.one_more_unit S c wc same side M ?_) L mem
    (by simpa using long)
  exact room _ inW

theorem Preferred.extra_test [IsAlgClosed K] (h : Preferred cost m o a u v)
    (S : Finset I) (c : Ends E Bool) (wc : m ≤ crossings c)
    (same : ∀ i ∈ S, a i = c) (side : I → Bool)
    (W : Submodule K (Table E K w))
    (room : ∀ F ∈ W, OneMore cost m c (outside S o a u v side) F) :
    ∃ φ : Table E K w →ₗ[K] K, W ≤ LinearMap.ker φ ∧
      ∀ M, φ (block S c o u v M) = M.trace := by
  let tr : Matrix (↥S) (↥S) K →ₗ[K] K :=
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := fun x M => by simp }
  apply extend_mod (block S c o u v) W tr
  intro M mem
  apply pencil_trace
  intro t
  apply h.one_more_unit S c wc same side
  exact room _ (by rw [map_smul]; exact W.smul_mem _ mem)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
