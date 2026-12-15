import DeltaCircuitAlgebraicComplexity.ValiantSpecializeLargePrimes

/-! All finite extensions in a fixed characteristic are tested by one algebraic closure. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
open MvPolynomial Finset
open scoped Classical

variable {σ K E : Type} [Field K] [Field E] {M : Model} {s : ℕ}

/-- The scalar map is chosen after collecting the constants of the whole
calculation. It need not be defined on the whole input field. -/
theorem to_closed (B : Type) [Field B] [Algebra B K] (E : Type) [Field E]
    [Algebra B E] [IsAlgClosed E] {q : MvPolynomial σ K} (h : feasible M q s)
    (p : MvPolynomial σ ℤ) :
    ∃ u : MvPolynomial σ E, feasible M u s ∧
      (u - over E p).support = (q - over K p).support := by
  obtain ⟨U,get⟩ := localize h p
  let R := Algebra.adjoin B (↑U : Set K)
  have inc : (↑U : Set K) ⊆ R := Algebra.subset_adjoin
  let : Algebra.FiniteType B R := Algebra.FiniteType.adjoin_of_finite U.finite_toSet
  obtain ⟨J,max⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field J
  let : Algebra.FiniteType B (R ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ B J) Ideal.Quotient.mk_surjective
  let := finite_of_finite_type_of_isJacobsonRing B (R ⧸ J)
  let := Algebra.IsAlgebraic.of_finite B (R ⧸ J)
  let f : R ⧸ J →ₐ[B] E := IsAlgClosed.lift
  exact get (R.restrictScalars ℤ) inc E (f.toRingHom.comp (Ideal.Quotient.mk J))

theorem exact_closed (B : Type) [Field B] [Algebra B K] (E : Type) [Field E]
    [Algebra B E] [IsAlgClosed E] {p : MvPolynomial σ ℤ} (h : feasible M (over K p) s) :
    feasible M (over E p) s := by
  obtain ⟨u,small,eq⟩ := to_closed B E h p
  have e : u = over E p := sub_eq_zero.mp (MvPolynomial.support_eq_empty.mp
    (by rw [eq,sub_self,support_zero]))
  exact e ▸ small

theorem prime_pass (l : ℕ) [Fact l.Prime] (p : MvPolynomial σ ℤ) :
    Pass p M s l ↔ feasible M (over (AlgebraicClosure (ZMod l)) p) s := by
  constructor
  · rintro ⟨L,field,fin,char,h⟩
    let := (ZMod.castHom (dvd_refl l) L).toAlgebra
    exact exact_closed (ZMod l) _ h
  · intro h
    let E := AlgebraicClosure (ZMod l)
    have ok : Prefix (fun _ => p) M (fun _ => s) 1 E := fun _ => h
    obtain ⟨L,field,fin,small,hp,_⟩ := finite_prefix ok 0
    have eql : ringChar E = l := CharP.eq E (ringChar.charP E) (inferInstance : CharP E l)
    have eq := (hp (by rw [eql]; exact (Fact.out : l.Prime).ne_zero)).trans eql
    exact ⟨L,field,fin,eq ▸ ringChar.charP L,small 0⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
