import DeltaCircuitAlgebraicComplexity.ValiantWireTraceTest

/-! One linear readout for any prescribed weights on the original cuts.
The same readout is used for every pair of factors with equal cut. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [IsAlgClosed K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

theorem Least.cut_test (h : Least m o a u v) (c : Ends E Bool) :
    ∃ φ : Table E K w →ₗ[K] K, ∀ i j, a i = a j →
      φ (piece (a i) o (u i) (v j)) = if a i = c ∧ i = j then 1 else 0 := by
  let S := univ.filter fun i => a i = c
  by_cases wide : m ≤ crossings c
  · obtain ⟨φ,kill,read,_⟩ := h.identity_test S c wide (fun _ hi => (mem_filter.mp hi).2)
      (fun _ => false)
    refine ⟨φ,fun i j same => ?_⟩
    by_cases yes : a i = c
    · have hi : i ∈ S := mem_filter.mpr ⟨mem_univ _,yes⟩
      have hj : j ∈ S := mem_filter.mpr ⟨mem_univ _,same.symm.trans yes⟩
      rw [yes]
      simpa [Subtype.ext_iff] using read ⟨i,hi⟩ ⟨j,hj⟩
    · have out : i ∉ S := fun mem => yes (mem_filter.mp mem).2
      rw [ite_eq_right (fun h => yes h.1)]
      exact LinearMap.mem_ker.mp (kill (in_space out (v j)))
  · refine ⟨0,fun i j _ => ?_⟩
    have ne : a i ≠ c := fun e => wide (e ▸ h.wide i)
    simp [ne]

theorem Least.weighted_test (h : Least m o a u v) (p : Ends E Bool → K) :
    ∃ φ : Table E K w →ₗ[K] K,
      (∀ i j, a i = a j → φ (piece (a i) o (u i) (v j)) = if i = j then p (a i) else 0) ∧
      φ (agree K) = ∑ i, p (a i) := by
  choose f read using h.cut_test
  let φ := ∑ c, p c • f c
  have hit (i j : I) (same : a i = a j) :
      φ (piece (a i) o (u i) (v j)) = if i = j then p (a i) else 0 := by
    have entry (c : Ends E Bool) := read c i j same
    by_cases eq : i = j
    · simp only [φ,LinearMap.sum_apply,LinearMap.smul_apply,entry,smul_eq_mul]
      simp [eq]
    · simp [φ,LinearMap.sum_apply,entry,eq]
  refine ⟨φ,hit,?_⟩
  have eq : agree K = ∑ i, piece (a i) o (u i) (v i) := by
    funext z
    rw [Finset.sum_apply,h.total]
  rw [eq,map_sum]
  exact sum_congr rfl fun i _ => by simpa using hit i i rfl

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
