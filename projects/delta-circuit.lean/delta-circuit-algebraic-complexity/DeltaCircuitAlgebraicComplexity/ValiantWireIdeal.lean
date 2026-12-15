import DeltaCircuitAlgebraicComplexity.ValiantWireResidue

/-! Integer certificates for simultaneous exclusion in every characteristic. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open MvPolynomial Finset Ideal
open scoped Classical

variable {K E I : Type} [Field K] [Fintype I] {w : ℕ}

abbrev Unknown (I E : Type) (w : ℕ) := Bool × I × Ends E (Fin w)
abbrev Equations (I E : Type) (w : ℕ) := MvPolynomial (Unknown I E w) ℤ

def equation (c : I → Ends E Bool) (o z : Ends E (Fin w)) : Equations I E w :=
  (if z.1 = z.2 then 1 else 0) -
    ∑ i, X (false,i,splice (c i) z o) * X (true,i,splice (c i) o z)

def relations (c : I → Ends E Bool) (o : Ends E (Fin w)) : Ideal (Equations I E w) :=
  Ideal.span (Set.range (equation c o))

def Realizes (K : Type) [Field K] (c : I → Ends E Bool) (o : Ends E (Fin w)) : Prop :=
  ∃ u v : I → Ends E (Fin w) → K, ∀ z,
    agree K z = ∑ i, u i (splice (c i) z o) * v i (splice (c i) o z)

variable {c : I → Ends E Bool} {o : Ends E (Fin w)}

theorem Realizes.proper (h : Realizes K c o) : (1 : Equations I E w) ∉ relations c o := by
  obtain ⟨u,v,eq⟩ := h
  let point (j : Unknown I E w) := if j.1 then v j.2.1 j.2.2 else u j.2.1 j.2.2
  let f := eval₂Hom (Int.castRingHom K) point
  have sub : relations c o ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    rintro _ ⟨z,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,equation,map_sub,map_sum,sub_eq_zero]
    simp only [apply_ite f,map_one,map_zero,map_mul]
    simpa only [f,eval₂Hom_X',point,Bool.false_eq_true,↓reduceIte,agree] using eq z
  intro one
  have bad : f 1 = 0 := RingHom.mem_ker.mp (sub one)
  exact one_ne_zero ((map_one f).symm.trans bad)

/-- A proper ideal produces a solution in a finite field, with the same cuts. -/
theorem realize_residue [Fintype E] (proper : (1 : Equations I E w) ∉ relations c o) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L), Realizes L c o := by
  let J := relations c o
  have nt : J ≠ ⊤ := fun e => proper ((Ideal.eq_top_iff_one J).mp e)
  let : Nontrivial (Equations I E w ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr nt
  have ft : Algebra.FiniteType ℤ (Equations I E w ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ J) Ideal.Quotient.mk_surjective
  obtain ⟨L,field,fin,⟨g⟩⟩ := @Specialize.residue (Equations I E w ⧸ J) _ _ ft
  let f := g.comp (Ideal.Quotient.mk J)
  refine ⟨L,field,fin,fun i x => f (X (false,i,x)),fun i x => f (X (true,i,x)),fun z => ?_⟩
  have hz : Ideal.Quotient.mk J (equation c o z) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self z))
  have vanish : f (equation c o z) = 0 := (congrArg g hz).trans (map_zero g)
  rw [equation,map_sub,sub_eq_zero,map_sum] at vanish
  by_cases e : z.1 = z.2 <;> simpa only [agree,e,↓reduceIte,map_one,map_zero,map_mul] using vanish

theorem unit_iff_no_finite_solution [Fintype E] :
    (1 : Equations I E w) ∈ relations c o ↔
      ∀ (L : Type) [Field L] [Finite L], ¬ Realizes L c o := by
  refine ⟨fun one _ _ _ sol => sol.proper one,fun no => ?_⟩
  by_contra h
  obtain ⟨L,field,fin,sol⟩ := realize_residue h
  exact no L sol

/-- There are only finitely many ordered cut lists for each length. -/
def UnitTests (E : Type) [Fintype E] (m w b : ℕ) (o : Ends E (Fin w)) : Prop :=
  ∀ n ≤ b, ∀ a : Fin n → Ends E Bool, (∀ i, m ≤ crossings (a i)) →
    (1 : Equations (Fin n) E w) ∈ relations a o

theorem units_iff [Fintype E] {m b : ℕ} :
    UnitTests E m w b o ↔ ∀ (L : Type) [Field L] [Finite L], ¬ WireSum L E m w b := by
  constructor
  · intro test L _ _ sum
    obtain ⟨J,fj,a,u,v,card,wide,eq⟩ := (products_iff o).mpr sum
    let e := (Fintype.equivFin J).symm
    have real : Realizes L (a ∘ e) o := by
      refine ⟨u ∘ e,v ∘ e,fun z => ?_⟩
      rw [eq]
      exact (Equiv.sum_comp e (fun i => u i (splice (a i) z o) * v i (splice (a i) o z))).symm
    exact real.proper (test _ card _ (fun i => wide (e i)))
  · intro no n le a wide
    apply unit_iff_no_finite_solution.mpr
    rintro L _ _ ⟨u,v,eq⟩
    exact no L ((products_iff o).mp ⟨Fin n,inferInstance,a,u,v,by simpa using le,wide,eq⟩)

theorem first_two_of_units
    (hard : ∀ N : ℕ, ∃ k ≥ N, ∃ m w t, FitsBoth k m w t ∧
      ∃ o, UnitTests (Fin (wireCount m)) m w (w^(8*k+1)-1) o) :
    VF K ⊂ VBP K ∧ VBP K ⊂ VP K := by
  apply first_two_of_finite_fields
  intro N
  obtain ⟨k,hk,m,w,t,fit,o,test⟩ := hard N
  refine ⟨k,hk,m,w,t,fit,?_⟩
  rintro L _ _ ⟨b,lt,I,fi,a,g,r,wide,low,eq,cost⟩
  exact units_iff.mp test L ⟨I,fi,a,g,r,wide,low,eq,by omega⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
