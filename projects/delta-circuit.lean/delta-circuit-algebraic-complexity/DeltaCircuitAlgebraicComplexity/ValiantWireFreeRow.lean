import DeltaCircuitAlgebraicComplexity.ValiantWireMinorTest

/-! A whole row of crossed products stays linearly independent modulo
the selected partner spaces of all outside terms. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

theorem Least.absorbed_zero_row (h : Least m o a u v) (S : Finset I)
    (ne : S.Nonempty) (same : ∀ i ∈ S, ∀ j ∈ S, a i = a j)
    (side : I → Bool) (A : I → I → K)
    (absorb : ∀ i ∈ S, (∑ j ∈ S, A i j • piece (a i) o (u i) (v j)) ∈
      outside S o a u v side) :
    ∃ i ∈ S, ∀ j ∈ S, A i j = 0 := by
  refine zero_row S ne A ?_
  intro T sub live
  obtain ⟨φ,d,one,kill,read⟩ := h.minor_test S T sub same live side
  refine ⟨d,one,fun i hi => ?_⟩
  have z := LinearMap.mem_ker.mp (kill (absorb i (sub hi)))
  rw [map_sum] at z
  refine Eq.trans ?_ z
  rw [← sum_subset sub (f := fun j => φ (A i j • piece (a i) o (u i) (v j))) (by
    intro j hj miss
    rw [map_smul,read i hi j hj,ite_eq_right miss,smul_zero])]
  exact sum_congr rfl fun j hj => by
    rw [map_smul,read i hi j (sub hj),ite_eq_left hj,smul_eq_mul]

/-- The row is chosen before any coefficients or outside replacements. -/
theorem Least.free_row (h : Least m o a u v) (S : Finset I)
    (ne : S.Nonempty) (same : ∀ i ∈ S, ∀ j ∈ S, a i = a j)
    (side : I → Bool) :
    ∃ i ∈ S, ∀ c : I → K,
      (∑ j ∈ S, c j • piece (a i) o (u i) (v j)) ∈ outside S o a u v side →
      ∀ j ∈ S, c j = 0 := by
  by_contra! fail
  have witness (i : I) : ∃ c : I → K, i ∈ S →
      (∑ j ∈ S, c j • piece (a i) o (u i) (v j)) ∈ outside S o a u v side ∧
      ∃ j ∈ S, c j ≠ 0 := by
    by_cases hi : i ∈ S
    · obtain ⟨c,hc,nonzero⟩ := fail i hi
      exact ⟨c,fun _ => ⟨hc,nonzero⟩⟩
    · exact ⟨0,fun mem => (hi mem).elim⟩
  choose A prop using witness
  obtain ⟨i,hi,all⟩ := h.absorbed_zero_row S ne same side A (fun i hi => (prop i hi).1)
  obtain ⟨j,hj,nz⟩ := (prop i hi).2
  exact nz (all j hj)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
