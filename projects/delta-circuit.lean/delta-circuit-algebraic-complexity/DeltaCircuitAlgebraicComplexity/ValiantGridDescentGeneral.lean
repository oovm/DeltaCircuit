import DeltaCircuitAlgebraicComplexity.ValiantGridDescentReplay
import DeltaCircuitAlgebraicComplexity.ValiantSpecializeCharacteristic

/-! Specialize the finitely many decoder entries before removing the finite extension loss. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.Descent
open Finset
open scoped Classical

open Ideal
variable {d : ℕ} {K E : Type} [Field K] [Field E] {c p r : ℝ}

/-- Every finite comparison can be replayed after reducing the coefficient
algebra. Equality with the natural target survives termwise cancellations. -/
theorem finite_data (B : Type) [CommRing B] [Algebra B E]
    {x : Format (Arena d) E} (t : Targets d E c x p) (h : Expanded c x r) :
    ∃ U : Finset E, ∀ R : Subalgebra B E, (↑U : Set E) ⊆ R →
      ∀ (L : Type) [Field L] (_ : R →+* L),
        ∃ y, Targets d L c y p ∧ Expanded c y r := by
  obtain ⟨w,rfl,ok⟩ := targets_nat t
  let := w.finite
  obtain ⟨U,get⟩ := replay_flat B (A := w.alphabet) (x := fun z => (w.data z : E)) h
  refine ⟨U,fun R inc L _ f => ?_⟩
  obtain ⟨u,eq,all⟩ := get R inc
  have same (z : Arena d → w.alphabet) : u z = (w.data z : R) := by
    apply Subtype.ext
    exact (congrFun eq z).trans (map_natCast R.val (w.data z)).symm
  have e : f ∘ u = (fun z => (w.data z : L)) := by
    funext z
    rw [Function.comp_apply,same,map_natCast]
  exact ⟨_,ok L,show Flat d L c w.alphabet (fun z => (w.data z : L)) r from e ▸ all L f⟩

theorem extension (E : Type) [Field E] [Algebra K E] (h : FlatBound d K c) :
    FlatBound d E c := by
  intro x p r t low
  obtain ⟨U,get⟩ := finite_data K t low
  let R := Algebra.adjoin K (↑U : Set E)
  have inc : (↑U : Set E) ⊆ R := Algebra.subset_adjoin
  let : Algebra.FiniteType K R := Algebra.FiniteType.adjoin_of_finite U.finite_toSet
  obtain ⟨J,max⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field J
  let : Algebra.FiniteType K (R ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K J) Ideal.Quotient.mk_surjective
  let := finite_of_finite_type_of_isJacobsonRing K (R ⧸ J)
  obtain ⟨y,hy,cheap⟩ := get R inc _ (Ideal.Quotient.mk J)
  exact finite_extension (R ⧸ J) h hy cheap

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.Descent
