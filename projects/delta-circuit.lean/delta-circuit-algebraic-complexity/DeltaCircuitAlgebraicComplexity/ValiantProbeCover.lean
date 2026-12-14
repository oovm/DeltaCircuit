import DeltaCircuitAlgebraicComplexity.ValiantProbeSpace
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Track the response of a state by two spaces shared with the other
states. One space holds scalar columns across probes, the other holds
perturbation rows already recorded across directions. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.ProbeSpace
open Submodule Module TrivSqZeroExt Finset
open scoped Classical

variable {K I J Q : Type} [Field K]

abbrev Space (K I : Type) [Field K] := Submodule K (I → K)

def Covered (A : Space K I) (H : Space K J) (x : Profile K I J) : Prop :=
  value x ∈ A ∧ ∃ r : I → J → K, (∀ i, (x i).snd - r i ∈ H) ∧
    ∀ j, (fun i => r i j) ∈ A

variable {A B : Space K I} {H L : Space K J} {x y : Profile K I J}

theorem Covered.mono (c : Covered A H x) (a : A ≤ B) (h : H ≤ L) :
    Covered B L x := by
  obtain ⟨v,r,d,f⟩ := c
  exact ⟨a v,r,fun i => h (d i),fun j => a (f j)⟩

theorem Covered.saved (v : value x ∈ A) (h : ∀ i, (x i).snd ∈ H) : Covered A H x :=
  ⟨v,0,fun i => by simpa using h i,fun _ => A.zero_mem⟩

theorem Covered.add (a : Covered A H x) (b : Covered A H y) : Covered A H (x+y) := by
  obtain ⟨vx,r,dr,fr⟩ := a
  obtain ⟨vy,s,ds,fs⟩ := b
  refine ⟨A.add_mem vx vy,r+s,fun i => ?_,fun j => A.add_mem (fr j) (fs j)⟩
  rw [Pi.add_apply,snd_add,Pi.add_apply,add_sub_add_comm]
  exact H.add_mem (dr i) (ds i)

theorem covered_sum {f : Q → Profile K I J} (s : Finset Q)
    (c : ∀ q ∈ s, Covered A H (f q)) : Covered A H (∑ q ∈ s, f q) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Covered.saved A.zero_mem (fun _ => H.zero_mem)
  | @insert q s h ih =>
    rw [sum_insert h]
    exact (c q (mem_insert_self _ _)).add (ih fun j hj => c j (mem_insert_of_mem hj))

theorem Covered.flat_mul (c : Covered A H x) (flat : Flat y) : Covered A H (x*y) := by
  obtain ⟨a,ha⟩ := flat
  obtain ⟨vx,r,dr,fr⟩ := c
  refine ⟨?_,fun i => (x i).fst • a.snd + a.fst • r i,fun i => ?_,fun j => ?_⟩
  · have e : value (x*y) = a.fst • value x := by funext i; simp [value,ha,mul_comm]
    rw [e]
    exact A.smul_mem _ vx
  · rw [Pi.mul_apply,ha,snd_mul,op_smul_eq_smul,add_sub_add_left_eq_sub,← smul_sub]
    exact H.smul_mem _ (dr i)
  · have e : (fun i => ((x i).fst • a.snd + a.fst • r i) j) =
        a.snd j • value x + a.fst • (fun i => r i j) := by
      funext i
      simp [value,mul_comm]
    rw [e]
    exact A.add_mem (A.smul_mem _ vx) (A.smul_mem _ (fr j))

variable [Fintype I] [Fintype J]

theorem rank_swap (r : I → J → K) :
    finrank K (span K (Set.range r)) =
      finrank K (span K (Set.range fun j i => r i j)) :=
  (Matrix.rank_eq_finrank_span_row (Matrix.of r)).symm.trans
    (Matrix.rank_eq_finrank_span_cols (Matrix.of r))

theorem Covered.record (c : Covered A H x) :
    ∃ V : Space K J, finrank K V ≤ finrank K A ∧ ∀ i, (x i).snd ∈ H ⊔ V := by
  obtain ⟨_,r,dr,fr⟩ := c
  refine ⟨span K (Set.range r),?_,fun i => ?_⟩
  · rw [rank_swap]
    exact finrank_mono (span_le.mpr (Set.range_subset_iff.mpr fr))
  · have h := Submodule.add_mem_sup (dr i)
      (show r i ∈ span K (Set.range r) from subset_span ⟨i,rfl⟩)
    rwa [sub_add_cancel] at h

theorem sup_dim (A B : Space K I) :
    finrank K ↥(A ⊔ B : Space K I) ≤ finrank K A + finrank K B := by
  have := finrank_sup_add_finrank_inf_eq A B
  omega

theorem line_dim (x : I → K) : finrank K (K ∙ x) ≤ 1 := by
  by_cases zero : x = 0
  · rw [span_singleton_eq_bot.mpr zero,finrank_bot]
    exact Nat.zero_le _
  · exact (finrank_span_singleton zero).le

/-- A varying entry consumes one new scalar column and records at most
one row direction per old scalar dimension. -/
theorem Covered.mul (c : Covered A H x) (y : Profile K I J)
    (fixed : ∃ v, ∀ i, (y i).snd = v) :
    ∃ U : Space K I, ∃ V : Space K J, finrank K U ≤ 1 ∧ finrank K V ≤ finrank K A ∧
      Covered (A ⊔ U) (H ⊔ V) (x*y) := by
  obtain ⟨V,dim,h⟩ := c.record
  obtain ⟨v,hv⟩ := fixed
  refine ⟨K ∙ value (x*y),V,line_dim _,dim,mem_sup_right (mem_span_singleton_self _),
    fun i => (x i).fst • v,fun i => ?_,fun j => ?_⟩
  · rw [Pi.mul_apply,snd_mul,hv,op_smul_eq_smul,add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (h i)
  · have e : (fun i => ((x i).fst • v) j) = v j • value x := by
      funext i
      simp [value,mul_comm]
    rw [e]
    exact mem_sup_left (A.smul_mem _ c.1)

end DeltaCircuit.AlgebraicComplexity.Valiant.ProbeSpace
