import DeltaCircuitAlgebraicComplexity.ValiantSpecializeCriterion
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! A common quotient for compatible finite budgets with varying ground fields. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
open MvPolynomial Finset
open scoped Classical

open Filter

variable {F : ℕ → Type} [∀ i, Field (F i)] {K σ : Type} [Field K]

abbrev large := (hyperfilter ℕ).toFilter

/-- The same scalar specialization is used at every length and at every gate. -/
def Agrees (φ : (∀ i, F i) →+* K) : Prop :=
  ∀ x y : ∀ i, F i, (∀ᶠ i in large, x i = y i) → φ x = φ y

theorem common_field (F : ℕ → Type) [∀ i, Field (F i)] :
    ∃ (K : Type) (_ : Field K) (φ : (∀ i, F i) →+* K), Agrees φ := by
  let I : Ideal (∀ i, F i) :=
    { carrier := {x | ∀ᶠ i in large, x i = 0}
      zero_mem' := .of_forall (fun _ => rfl)
      add_mem' := fun {x y} hx hy => (hx.and hy).mono fun i h => by
        change x i + y i = 0
        rw [h.1,h.2,zero_add]
      smul_mem' := fun x y hy => hy.mono fun i h => by
        change x i * y i = 0
        rw [h,mul_zero] }
  have proper : I ≠ ⊤ := by
    apply (Ideal.ne_top_iff_one I).mpr
    intro bad
    obtain ⟨i,hi⟩ := (show ∀ᶠ i in large, (1 : F i) = 0 from bad).exists
    exact one_ne_zero hi
  obtain ⟨J,max,inc⟩ := Ideal.exists_le_maximal I proper
  let := Ideal.Quotient.field J
  refine ⟨_,inferInstance,Ideal.Quotient.mk J,fun x y h => Ideal.Quotient.eq.mpr (inc ?_)⟩
  exact h.mono fun i hi => sub_eq_zero.mpr hi

/-- One polynomial over the product ring both represents the sequence on a
large set and gives the proposed output after taking the common quotient. -/
def Tracks (φ : (∀ i, F i) →+* K) (p : MvPolynomial σ K)
    (q : ∀ i, MvPolynomial σ (F i)) : Prop :=
  ∃ u : MvPolynomial σ (∀ i, F i), MvPolynomial.map φ u = p ∧
    ∀ᶠ i in large, MvPolynomial.map (Pi.evalRingHom F i) u = q i

variable {φ : (∀ i, F i) →+* K} {p r : MvPolynomial σ K}
  {q t : ∀ i, MvPolynomial σ (F i)}

theorem Tracks.unique (hp : Tracks φ p q) (hr : Tracks φ r t) (a : Agrees φ)
    (h : ∀ᶠ i in large, q i = t i) : p = r := by
  obtain ⟨u,rfl,hu⟩ := hp
  obtain ⟨v,rfl,hv⟩ := hr
  ext1 d
  rw [coeff_map,coeff_map]
  apply a
  exact (hu.and (hv.and h)).mono fun i hi => by
    have e := congrArg (fun w : MvPolynomial σ (F i) => w.coeff d)
      (hi.1.trans (hi.2.2.trans hi.2.1.symm))
    rw [coeff_map,coeff_map] at e
    exact e

theorem Tracks.int (φ : (∀ i, F i) →+* K) (w : MvPolynomial σ ℤ) :
    Tracks φ (over K w) (fun i => over (F i) w) :=
  ⟨over (∀ i, F i) w,map_over φ w,.of_forall fun i => map_over (Pi.evalRingHom F i) w⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
