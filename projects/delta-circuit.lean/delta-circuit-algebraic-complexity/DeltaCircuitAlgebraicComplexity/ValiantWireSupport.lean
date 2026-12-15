import DeltaCircuitAlgebraicComplexity.ValiantWirePivot

/-! A minimal nonempty set with no zero row supplies one private row for
each of its columns. Coefficients may cancel and the field is arbitrary. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K I : Type} [Field K]

theorem private_columns (S : Finset I) (ne : S.Nonempty) (A : I → I → K)
    (live : ∀ i ∈ S, ∃ j ∈ S, A i j ≠ 0) :
    ∃ T ⊆ S, T.Nonempty ∧ ∀ j ∈ T, ∃ i ∈ T, A i j ≠ 0 ∧
      ∀ l ∈ T, l ≠ j → A i l = 0 := by
  let good (T : Finset I) := T.Nonempty ∧ ∀ i ∈ T, ∃ j ∈ T, A i j ≠ 0
  let pool := S.powerset.filter good
  have mem : S ∈ pool := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ne,live⟩
  obtain ⟨T,ht,minimum⟩ := exists_min_image pool Finset.card ⟨S,mem⟩
  obtain ⟨sub,nonempty,rows⟩ := mem_filter.mp ht
  have incl := mem_powerset.mp sub
  refine ⟨T,incl,nonempty,fun j hj => ?_⟩
  by_cases empty : (T.erase j) = ∅
  · obtain ⟨k,hk,nz⟩ := rows j hj
    have only (l) (hl : l ∈ T) : l = j := by
      by_contra diff
      have hit := mem_erase.mpr ⟨diff,hl⟩
      rw [empty] at hit
      exact notMem_empty _ hit
    exact ⟨j,hj,only k hk ▸ nz,fun l hl diff => (diff (only l hl)).elim⟩
  have fail : ¬ ∀ i ∈ T.erase j, ∃ l ∈ T.erase j, A i l ≠ 0 := by
    intro survive
    have smaller : T.erase j ∈ pool := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans incl),nonempty_iff_ne_empty.mpr empty,survive⟩
    exact (not_lt_of_ge (minimum _ smaller)) (card_erase_lt_of_mem hj)
  push Not at fail
  obtain ⟨i,hi,zero⟩ := fail
  have inT := (mem_erase.mp hi).2
  obtain ⟨l,hl,nz⟩ := rows i inT
  have eq : l = j := by
    by_contra diff
    exact nz (zero l (mem_erase.mpr ⟨diff,hl⟩))
  exact ⟨i,inT,eq ▸ nz,fun k hk diff => zero k (mem_erase.mpr ⟨diff,hk⟩)⟩

/-- If every nonempty principal subarray has a right kernel vector of
nonzero coordinate sum, then at least one entire row vanishes. -/
theorem zero_row (S : Finset I) (ne : S.Nonempty) (A : I → I → K)
    (test : ∀ T ⊆ S, T.Nonempty → ∃ d : I → K, (∑ j ∈ T, d j) = 1 ∧
      ∀ i ∈ T, (∑ j ∈ T, A i j * d j) = 0) :
    ∃ i ∈ S, ∀ j ∈ S, A i j = 0 := by
  by_contra! live
  obtain ⟨T,sub,ht,cols⟩ := private_columns S ne A live
  obtain ⟨d,one,ker⟩ := test T sub ht
  have vanish (j) (hj : j ∈ T) : d j = 0 := by
    obtain ⟨i,hi,nz,only⟩ := cols j hj
    have eq := ker i hi
    rw [sum_eq_single_of_mem j hj] at eq
    · exact (mul_eq_zero.mp eq).resolve_left nz
    · intro l hl diff
      rw [only l hl diff,zero_mul]
  rw [sum_eq_zero vanish] at one
  exact zero_ne_one one

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
