import DeltaCircuitAlgebraicComplexity.ValiantGridTwoThresholds
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Field.ZMod

/-! Over the binary field, a separating functional is a subset of
equations. Such a subset certifies inconsistency in both directions. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {E V : Type} [Fintype E] [AddCommGroup V] [Module (ZMod 2) V]

theorem binary_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h := x.val_lt
  rcases (show x.val = 0 ∨ x.val = 1 by omega) with a | a
  · exact Or.inl ((ZMod.val_injective 2) (by rw [a,ZMod.val_zero]))
  · exact Or.inr ((ZMod.val_injective 2) (by rw [a,ZMod.val_one_eq_one_mod]))

theorem dual_as_subset (f : (E → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ∃ s : Finset E, ∀ x, f x = ∑ i ∈ s, x i := by
  classical
  let e := fun i : E => (Pi.single i 1 : E → ZMod 2)
  refine ⟨Finset.univ.filter (fun i => f (e i) = 1),?_⟩
  intro x
  have decomp : x = ∑ i, x i • e i := by
    funext j
    simp [e,Finset.sum_apply,Pi.single_apply]
  calc
    f x = f (∑ i, x i • e i) := congrArg f decomp
    _ = _ := by
      rw [map_sum,Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases binary_cases (f (e i)) with h | h <;> simp [map_smul,h]

theorem binary_inconsistent_iff (L : V →ₗ[ZMod 2] (E → ZMod 2)) (b : E → ZMod 2) :
    (¬∃ x, L x = b) ↔
      ∃ s : Finset E, (∀ x, ∑ i ∈ s, L x i = 0) ∧ ∑ i ∈ s, b i = 1 := by
  constructor
  · intro bad
    have nz : L.range.mkQ b ≠ 0 := by
      rw [Submodule.mkQ_apply,Ne,Submodule.Quotient.mk_eq_zero,LinearMap.mem_range]
      exact bad
    obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) nz
    obtain ⟨s,eq⟩ := dual_as_subset (φ.comp L.range.mkQ)
    refine ⟨s,?_,(eq b).symm.trans hφ⟩
    intro x
    rw [← eq,LinearMap.comp_apply,Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self L x),map_zero]
  · rintro ⟨s,zero,one⟩ ⟨x,rfl⟩
    exact zero_ne_one ((zero x).symm.trans one)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
