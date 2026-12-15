import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import DeltaCircuitAlgebraicComplexity.ValiantChainLayer

/-! Every nonzero finite-type integer algebra admits a map to a finite field. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
open MvPolynomial Finset
open scoped Classical

open Ideal

/-- Over the integers the radical of zero is zero. Testing the multiplier
three suffices, since the only integral units are one and minus one. -/
theorem jacobson_int : IsJacobsonRing ℤ := by
  refine isJacobsonRing_iff_prime_eq.mpr fun P hP => ?_
  by_cases zero : P = ⊥
  · subst P
    rw [Ideal.jacobson_bot,eq_bot_iff]
    intro x hx
    have unit := Int.isUnit_iff.mp (Ring.mem_jacobson_iff.mp hx 3)
    rw [Ideal.mem_bot]
    omega
  · have : P.IsMaximal := Ring.HasFiniteQuotients.maximalOfPrime zero
    exact Ideal.jacobson_eq_self_of_isMaximal

theorem finite_field (L : Type) [Field L] [Algebra.FiniteType ℤ L] : Finite L := by
  let : IsJacobsonRing ℤ := jacobson_int
  let := finite_of_finite_type_of_isJacobsonRing ℤ L
  let J := Ideal.under ℤ (⊥ : Ideal L)
  have max : J.IsMaximal := Algebra.ker_algebraMap_isMaximal_of_isIntegral ℤ L
  have nz := Ring.ne_bot_of_isMaximal_of_not_isField max Int.not_isField
  have : Finite (ℤ ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient nz
  have : Module.Finite (ℤ ⧸ J) (L ⧸ (⊥ : Ideal L)) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Finite (L ⧸ (⊥ : Ideal L)) := Module.finite_of_finite (ℤ ⧸ J)
  exact Finite.of_injective _ (Ideal.Quotient.mk (⊥ : Ideal L)).injective

theorem residue (R : Type) [CommRing R] [Nontrivial R] [Algebra.FiniteType ℤ R] :
    ∃ (L : Type) (_ : Field L) (_ : Finite L), Nonempty (R →+* L) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  have : Algebra.FiniteType ℤ (R ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ m) Ideal.Quotient.mk_surjective
  exact ⟨R ⧸ m,inferInstance,@finite_field (R ⧸ m) _ this,⟨Ideal.Quotient.mk m⟩⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
