import DeltaCircuitAlgebraicComplexity.ValiantWireSliceProjection

/-! Exact cancellation of the two slice spaces modulo the one direction
of local equality. The selected subtotal recovers that direction itself. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

open Module Submodule

def sliceSpace (J : Set E) (F : Table E K w) :=
  span K (Set.range (frozen J F))

omit [Fintype E] in
theorem frozen_agree (J : Set E) (z : Input E w) :
    frozen J (agree K) z ∈ K ∙ onBlock K J := by
  let s : Input E w := (z.1,z.1)
  refine Submodule.mem_span_singleton.mpr ⟨agree K (install J s z),?_⟩
  funext t
  have eq := congrFun (reinsert_agree (K := K) J t) (install J s z)
  have overwrite : install J t (install J s z) = install J t z := by
    apply Prod.ext <;> funext e <;> by_cases he : e ∈ J <;> simp [install,he]
  have yes : onBlock K J (install J s z) = 1 := by
    refine ite_eq_left ?_
    intro e he
    simp [install,he,s]
  change onBlock K J (install J s z) * agree K (install J t (install J s z)) =
    onBlock K J t * agree K (install J s z) at eq
  rw [overwrite,yes,one_mul] at eq
  exact (mul_comm _ _).trans eq.symm

theorem Least.slice_balance (h : Least m o a u v) (S : Finset I) (ne : S.Nonempty)
    (J : Set E) (side : I → Bool) (locality : ∀ i ∉ S, readsBlock J (a i) (side i)) :
    sliceSpace J (portion S o a u v) =
      (K ∙ onBlock K J) ⊔ sliceSpace J (portion (univ \ S) o a u v) := by
  let F := portion S o a u v
  let G := portion (univ \ S) o a u v
  have eq (z : Input E w) : frozen J G z + frozen J F z = frozen J (agree K) z := by
    have sum : G + F = agree K := by
      unfold G F portion
      rw [sum_sdiff (subset_univ S)]
      funext t
      rw [Finset.sum_apply,h.total]
    exact congrArg (fun H => frozen J H z) sum
  obtain ⟨φ,_,_,read⟩ := h.block_readout S ne J side locality
  have line : K ∙ onBlock K J ≤ sliceSpace J F :=
    (span_singleton_le_iff_mem _ _).mpr (recovery_span J F φ read)
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨z,rfl⟩
    rw [show frozen J F z = frozen J (agree K) z - frozen J G z from
      eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (eq z))]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (frozen_agree J z))
      (Submodule.mem_sup_right (subset_span (Set.mem_range_self z)))
  · refine sup_le line (span_le.mpr ?_)
    rintro _ ⟨z,rfl⟩
    rw [show frozen J G z = frozen J (agree K) z - frozen J F z from
      eq_sub_iff_add_eq.mpr (eq z)]
    exact Submodule.sub_mem _ (line (frozen_agree J z)) (subset_span (Set.mem_range_self z))

theorem Least.slice_bounds (h : Least m o a u v) (S : Finset I) (ne : S.Nonempty)
    (J : Set E) (side : I → Bool) (locality : ∀ i ∉ S, readsBlock J (a i) (side i)) :
    sliceDim J (portion (univ \ S) o a u v) ≤ sliceDim J (portion S o a u v) ∧
    sliceDim J (portion S o a u v) ≤ 1 + sliceDim J (portion (univ \ S) o a u v) := by
  let V := sliceSpace J (portion (univ \ S) o a u v)
  let L : Submodule K (Table E K w) := K ∙ onBlock K J
  change finrank K V ≤ finrank K (sliceSpace J (portion S o a u v)) ∧
    finrank K (sliceSpace J (portion S o a u v)) ≤ 1 + finrank K V
  rw [h.slice_balance S ne J side locality]
  refine ⟨Submodule.finrank_mono le_sup_right,?_⟩
  have small : finrank K L ≤ 1 := by
    simpa using (finrank_span_le_card (R := K) ({onBlock K J} : Set (Table E K w)))
  have dim := Submodule.finrank_sup_add_finrank_inf_eq L V
  change finrank K ↥(L ⊔ V) ≤ 1 + finrank K V
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
