import DeltaCircuitAlgebraicComplexity.ValiantWireConcentrated

/-! All tests take place on one fixed minimum sum. An exact transfer
to another cut needs a strictly more populated source cut. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

open Module Columns

variable {d : Ends E Bool} {S : Finset I}

theorem loadCost_lt (a : I → Ends E Bool) {d c : Ends E Bool} (ne : c ≠ d)
    (le : multiplicity a c ≤ multiplicity a d) :
    loadCost a d d < loadCost a d c := by
  simp [loadCost,offCut,ne]
  omega

theorem loadCost_gap (a : I → Ends E Bool) (d : Ends E Bool) (S : Finset I)
    (le : ∀ i ∈ S, multiplicity a (a i) ≤ multiplicity a d)
    (off : ∃ i ∈ S, a i ≠ d) :
    S.card * loadCost a d d < ∑ i ∈ S, loadCost a d (a i) := by
  rw [← smul_eq_mul,← sum_const]
  apply Finset.sum_lt_sum
  · intro i hi
    by_cases eq : a i = d
    · rw [eq]
    · exact (loadCost_lt a eq (le i hi)).le
  · obtain ⟨i,hi,ne⟩ := off
    exact ⟨i,hi,loadCost_lt a ne (le i hi)⟩

theorem Concentrated.strict_transfer (h : Concentrated m o a u v)
    (wide : m ≤ crossings d)
    (le : ∀ i ∈ S, multiplicity a (a i) ≤ multiplicity a d)
    (off : ∃ i ∈ S, a i ≠ d)
    (side : I → Bool) {G : Table E K w} (mem : G ∈ outside S o a u v side) :
    S.card < cutRank d (agree K - G) :=
  (h.prefer d).strict_residual S side mem d wide (loadCost_gap a d S le off)

theorem Concentrated.heavier_source (h : Concentrated m o a u v)
    (wide : m ≤ crossings d) (off : ∃ i ∈ S, a i ≠ d)
    (side : I → Bool) {G : Table E K w} (mem : G ∈ outside S o a u v side)
    (small : cutRank d (agree K - G) ≤ S.card) :
    ∃ j ∈ S, multiplicity a d < multiplicity a (a j) := by
  by_contra! le
  exact (h.strict_transfer wide le off side mem).not_ge small

theorem Concentrated.tight_iff_native (h : Concentrated m o a u v)
    (wide : m ≤ crossings d)
    (le : ∀ i ∈ S, multiplicity a (a i) ≤ multiplicity a d) :
    finrank K (pool K (columnFamily d o a u v) S) = S.card ↔ S ⊆ nativeGroup a d := by
  refine ⟨fun eq i hi => mem_filter.mpr ⟨mem_univ i,?_⟩,h.toLeast.native_tight wide S⟩
  by_contra ne
  exact ((h.prefer d).strict_columns S d wide
    (loadCost_gap a d S le ⟨i,hi,ne⟩)).ne eq.symm

theorem Concentrated.reserve_max (h : Concentrated m o a u v)
    (wide : m ≤ crossings d) (top : ∀ i, multiplicity a (a i) ≤ multiplicity a d)
    (x : Table E K w) :
    (∃ y : I → Input E w,
      let c := fun i => readColumn d (piece (a i) o (u i) (v i)) (y i)
      LinearIndependent K c ∧ x ∉ Submodule.span K (Set.range c)) ↔
    x ∉ pool K (columnFamily d o a u v) (nativeGroup a d) := by
  have ok := h.toLeast.enough_columns d wide
  constructor
  · rintro ⟨y,ind,out⟩
    exact (ok.reserve_iff x).mp ⟨_,fun i => ⟨y i,rfl⟩,ind,out⟩ _
      (h.toLeast.native_tight wide _ (Subset.refl _))
  · intro outside
    obtain ⟨c,mem,ind,out⟩ := ok.reserve x fun S tight hx =>
      outside (mono ((h.tight_iff_native wide (fun i _ => top i)).mp tight) hx)
    choose y eq using mem
    refine ⟨y,?_⟩
    dsimp only
    simp_rw [eq]
    exact ⟨ind,out⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
