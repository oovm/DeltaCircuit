import DeltaCircuitAlgebraicComplexity.ValiantAmplifyDifferences

/-! Each erroneous monomial meeting every group spoils at most one projection. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
open MvPolynomial Finset
open scoped Classical

variable {σ I A K : Type} [Field K] [DecidableEq A]

def select (z : I → A) : Input σ I A → MvPolynomial σ K
  | .inl x => X x
  | .inr (i,a) => if z i = a then 1 else 0

theorem simple_select (z : I → A) : Simple (select (σ := σ) (K := K) z) := by
  rintro (x|⟨i,a⟩)
  · exact .inr ⟨x,rfl⟩
  · by_cases e : z i = a
    · exact .inl ⟨1,by simp [select,e]⟩
    · exact .inl ⟨0,by simp [select,e]⟩

theorem forced (z : I → A) {d : Input σ I A →₀ ℕ} {c : K}
    (survive : bind₁ (select z) (monomial d c) ≠ 0)
    (i : I) (a : A) (used : d (.inr (i,a)) ≠ 0) : z i = a := by
  by_contra ne
  apply survive
  rw [bind₁_monomial,prod_eq_zero (Finsupp.mem_support_iff.mpr used),mul_zero]
  simp [select,ne,zero_pow used]

/-- Each nonzero projected polynomial needs its own distinct monomial.
No bound on its degree in either the old or new variables is used. -/
theorem distinct {p : MvPolynomial (Input σ I A) K}
    (all : ∀ d ∈ p.support, ∀ i, ∃ a, d (.inr (i,a)) ≠ 0)
    {z y : I → A} {d : Input σ I A →₀ ℕ} (hd : d ∈ p.support)
    (hz : bind₁ (select z) (monomial d (p.coeff d)) ≠ 0)
    (hy : bind₁ (select y) (monomial d (p.coeff d)) ≠ 0) : z = y := by
  funext i
  obtain ⟨a,ha⟩ := all d hd i
  exact (forced z hz i a ha).trans (forced y hy i a ha).symm

variable [Fintype I] [Fintype A]

theorem exposure (p : MvPolynomial (Input σ I A) K)
    (all : ∀ d ∈ p.support, ∀ i, ∃ a, d (.inr (i,a)) ≠ 0)
    (S : Finset (I → A)) (bad : ∀ z ∈ S, bind₁ (select z) p ≠ 0) :
    S.card ≤ p.support.card := by
  have witness (z : I → A) (hz : z ∈ S) :
      ∃ d ∈ p.support, bind₁ (select z) (monomial d (p.coeff d)) ≠ 0 := by
    by_contra! h
    apply bad z hz
    conv_lhs => rw [as_sum p,map_sum]
    exact sum_eq_zero h
  choose f hf he using witness
  let g : S → p.support := fun z => ⟨f z.1 z.2,hf z.1 z.2⟩
  have inj : Function.Injective g := by
    rintro ⟨z,hz⟩ ⟨y,hy⟩ same
    have eq : f z hz = f y hy := congrArg Subtype.val same
    have live := he z hz
    rw [eq] at live
    exact Subtype.ext (distinct all (hf y hy) live (he y hy))
  simpa using Fintype.card_le_of_injective g inj

theorem clean (p : MvPolynomial (Input σ I A) K)
    (all : ∀ d ∈ p.support, ∀ i, ∃ a, d (.inr (i,a)) ≠ 0)
    (few : p.support.card < Fintype.card A ^ Fintype.card I) :
    ∃ z : I → A, bind₁ (select z) p = 0 := by
  by_contra! h
  have le := exposure p all univ (fun z _ => h z)
  rw [card_univ,Fintype.card_fun] at le
  exact few.not_ge le

end DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
