import DeltaCircuitAlgebraicComplexity.ValiantWireActualColumns
import DeltaCircuitAlgebraicComplexity.ValiantWireReservedColumn

/-! Minimize the number of terms off a prescribed cut after minimizing
length. Exactly the terms already on that cut force column directions. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

open Columns Module

def offCut (d c : Ends E Bool) : ℕ := if c = d then 0 else 1

def nativeGroup (a : I → Ends E Bool) (d : Ends E Bool) :=
  univ.filter fun i => a i = d

variable {d : Ends E Bool}

theorem Least.native_tight (h : Least m o a u v) (wide : m ≤ crossings d)
    (S : Finset I) (native : S ⊆ nativeGroup a d) :
    finrank K (pool K (columnFamily d o a u v) S) = S.card := by
  let f : ↥S → Table E K w := fun i x => u i (splice d x o)
  have sub : pool K (columnFamily d o a u v) S ≤ Submodule.span K (Set.range f) := by
    rw [pool,Submodule.span_le]
    rintro _ ⟨i,hi,y,rfl⟩
    have eq : a i = d := (mem_filter.mp (native hi)).2
    have col : readColumn d (piece (a i) o (u i) (v i)) y =
        v i (splice d o y) • f ⟨i,hi⟩ := by
      funext x
      simp only [readColumn,piece,eq,splice_left,splice_right,f,Pi.smul_apply,smul_eq_mul,mul_comm]
    rw [col]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  refine le_antisymm ((Submodule.finrank_mono sub).trans ?_) (h.enough_columns d wide S)
  have ub := finrank_range_le_card (R := K) f
  rw [Fintype.card_coe] at ub
  exact ub

theorem Preferred.tight_iff_native (h : Preferred (offCut d) m o a u v)
    (wide : m ≤ crossings d) (S : Finset I) :
    finrank K (pool K (columnFamily d o a u v) S) = S.card ↔ S ⊆ nativeGroup a d := by
  refine ⟨fun eq i hi => mem_filter.mpr ⟨mem_univ i,?_⟩,h.toLeast.native_tight wide S⟩
  by_contra away
  have le := single_le_sum (f := fun j => offCut d (a j)) (fun _ _ => Nat.zero_le _) hi
  have less : S.card * offCut d d < ∑ j ∈ S, offCut d (a j) := by
    exact lt_of_lt_of_le (by simp [offCut,away]) le
  exact (h.strict_columns S d wide less).ne eq.symm

theorem Preferred.reserve_iff_native (h : Preferred (offCut d) m o a u v)
    (wide : m ≤ crossings d) (x : Table E K w) :
    (∃ y : I → Input E w,
      let c := fun i => readColumn d (piece (a i) o (u i) (v i)) (y i)
      LinearIndependent K c ∧ x ∉ Submodule.span K (Set.range c)) ↔
    x ∉ pool K (columnFamily d o a u v) (nativeGroup a d) := by
  have ok := h.toLeast.enough_columns d wide
  constructor
  · rintro ⟨y,ind,out⟩
    exact (ok.reserve_iff x).mp ⟨_,fun i => ⟨y i,rfl⟩,ind,out⟩ _
      ((h.tight_iff_native wide _).mpr (Subset.refl _))
  · intro outside
    obtain ⟨c,mem,ind,out⟩ := ok.reserve x fun S tight hx =>
      outside (mono ((h.tight_iff_native wide S).mp tight) hx)
    choose y eq using mem
    refine ⟨y,?_⟩
    dsimp only
    simp_rw [eq]
    exact ⟨ind,out⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
