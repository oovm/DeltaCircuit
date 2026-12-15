import DeltaCircuitAlgebraicComplexity.ValiantGridDecoderSpace
import DeltaCircuitAlgebraicComplexity.ValiantBlockCriterion
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Expand one local matrix per site in a field basis after grouping independent copies. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.Descent
open Finset
open scoped Classical

variable {I A B J K E : Type} [Field K] [Field E] [Algebra K E]
  [Fintype I] [DecidableEq I] [Fintype J] [Fintype A]

theorem retract (K E : Type) [Field K] [Field E] [Algebra K E] :
    ∃ π : E →ₗ[K] K, ∀ x, π (algebraMap K E x) = x := by
  obtain ⟨π,h⟩ := (Algebra.linearMap K E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K E).injective)
  exact ⟨π,fun x => LinearMap.congr_fun h x⟩

theorem split_product (b : Module.Basis J K E) (π : E →ₗ[K] K) (x : K) (w : I → E) :
    π (algebraMap K E x * ∏ i, w i) =
      ∑ z : I → J, π (∏ i, b (z i)) * (x * ∏ i, b.repr (w i) (z i)) := by
  have e : (∏ i, w i) = ∑ z : I → J, ∏ i, b.repr (w i) (z i) • b (z i) := by
    rw [← Fintype.prod_sum (fun i j => b.repr (w i) j • b j)]
    simp_rw [b.sum_repr]
  rw [e,mul_sum,map_sum]
  apply sum_congr rfl
  intro z _
  simp only [Algebra.smul_def,prod_mul_distrib,← map_prod,← mul_assoc,← map_mul]
  rw [← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm,mul_assoc]

def coordinate (b : Module.Basis J K E) (L : I → A → B → E) (z : I → J) :
    I → A → B → K := fun i x y => b.repr (L i x y) (z i)

theorem split_action (b : Module.Basis J K E) (π : E →ₗ[K] K)
    (x : Tensor I A K) (L : I → A → B → E) :
    π ∘ action (algebraMap K E ∘ x) L =
      ∑ z : I → J, π (∏ i, b (z i)) • action x (coordinate b L z) := by
  funext y
  simp only [Function.comp_apply,action,map_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp_rw [split_product b π,Finset.mul_sum]
  exact sum_comm

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.Descent
