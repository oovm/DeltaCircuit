import DeltaCircuitAlgebraicComplexity.ValiantCrossPencil

/-! Normalize one address and optimize its rank jointly across all variations. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I U V : Type} [Field K] [Infinite K] [Fintype I]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U] [AddCommGroup V] [Module K V]

/-- The pivot has coefficient one on the distinguished address. All
other directions carry its kernel into its image, at the same pivot. -/
theorem common_pivot (F : U →ₗ[K] V) (G : I → U →ₗ[K] V) :
    ∃ t : I → K, ∀ j x, (F + ∑ i, t i • G i) x = 0 →
      G j x ∈ LinearMap.range (F + ∑ i, t i • G i) := by
  let P (t : I → K) := F + ∑ i, t i • G i
  let f (t : I → K) := Module.finrank K (LinearMap.range (P t))
  have fin : (Set.range f).Finite :=
    (Set.finite_Iic (Module.finrank K U)).subset (by
      rintro _ ⟨t,rfl⟩
      exact (P t).finrank_range_le)
  obtain ⟨_,⟨t,rfl⟩,top⟩ := Set.exists_max_image (Set.range f) id fin
    (Set.range_nonempty _)
  refine ⟨t,?_⟩
  intro j x zero
  by_contra out
  obtain ⟨c,nz,gt⟩ := pencil_escape (P t) (G j) x zero out
  let w (i : I) := t i + if i = j then (-c)⁻¹ else 0
  have eq : G j - c • P t = (-c) • P w := by
    have h : P w = P t + (-c)⁻¹ • G j := by
      simp [P,w,add_smul,Finset.sum_add_distrib,ite_smul,add_assoc]
    rw [h,smul_add (-c),smul_inv_smul₀ (neg_ne_zero.mpr nz),neg_smul,add_comm,sub_eq_add_neg]
  rw [eq,LinearMap.range_smul _ _ (neg_ne_zero.mpr nz)] at gt
  exact (not_lt_of_ge (top (f w) ⟨w,rfl⟩)) gt

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
