import DeltaCircuitAlgebraicComplexity.ValiantGridDescentOften
import DeltaCircuitAlgebraicComplexity.ValiantSpecializeHierarchy

/-! Exactly preserve the support of a circuit error in every sufficiently large characteristic. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
open MvPolynomial Finset
open scoped Classical

open Chain.Network.Grid.Descent

variable {σ K : Type} [Field K] {s : ℕ} {M : Model}

/-- The same error support occurs modulo every sufficiently large prime,
in some finite extension of its prime field. -/
theorem cofinite_errors [CharZero K] {q : MvPolynomial σ K} (h : feasible M q s)
    (p : MvPolynomial σ ℤ) :
    ∃ B : ℕ, ∀ (l : ℕ) [Fact l.Prime], B < l →
      ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L l) (u : MvPolynomial σ L),
        feasible M u s ∧ (u - over L p).support = (q - over K p).support := by
  obtain ⟨U,get⟩ := localize h p
  let R := Algebra.adjoin ℤ (↑U : Set K)
  have inc : (↑U : Set K) ⊆ R := Algebra.subset_adjoin
  let : Algebra.FiniteType ℤ R := Algebra.FiniteType.adjoin_of_finite U.finite_toSet
  obtain ⟨B,g⟩ := prime_quotient R
  refine ⟨B,fun l _ big => ?_⟩
  obtain ⟨L,field,fin,char,⟨f⟩⟩ := g l big
  exact ⟨L,field,fin,char,get R inc L f⟩

def Pass (p : MvPolynomial σ ℤ) (M : Model) (s l : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : CharP L l), feasible M (over L p) s

theorem cofinite_pass [CharZero K] {p : MvPolynomial σ ℤ} (h : feasible M (over K p) s) :
    ∃ B : ℕ, ∀ (l : ℕ) [Fact l.Prime], B < l → Pass p M s l := by
  obtain ⟨B,g⟩ := cofinite_errors h p
  refine ⟨B,fun l _ big => ?_⟩
  obtain ⟨L,field,fin,char,u,small,eq⟩ := g l big
  have e : u = over L p := sub_eq_zero.mp (MvPolynomial.support_eq_empty.mp
    (by rw [eq,sub_self,support_zero]))
  exact ⟨L,field,fin,char,e ▸ small⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
