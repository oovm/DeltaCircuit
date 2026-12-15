import DeltaCircuitAlgebraicComplexity.ValiantSpecializeProgram

/-! One finite residue field preserves the exact error sets of all tasks in a finite collection, even across models. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
open MvPolynomial Finset
open scoped Classical

variable {σ K : Type} [Field K] {s : ℕ}

inductive Model
  | formula
  | program (m : Mode)

def feasible : Model → Measure K
  | .formula => Formula
  | .program m => Computes m

theorem localize {q : MvPolynomial σ K} {M : Model} (small : feasible M q s)
    (p : MvPolynomial σ ℤ) :
    ∃ U : Finset K, ∀ R : Subalgebra ℤ K, (↑U : Set K) ⊆ R →
      ∀ (L : Type) [Field L] (_ : R →+* L),
        ∃ u : MvPolynomial σ L, feasible M u s ∧
          (u - over L p).support = (q - over K p).support := by
  have run : ∃ S : Finset K, ∀ R : Subalgebra ℤ K, (↑S : Set K) ⊆ R →
      ∀ (L : Type) [Field L] (f : R →+* L),
        ∃ w : MvPolynomial σ R, MvPolynomial.map R.val.toRingHom w = q ∧
          feasible M (MvPolynomial.map f w) s := by
    cases M with
    | formula =>
      obtain ⟨_,tr,le⟩ := small
      obtain ⟨S,h⟩ := replay tr
      refine ⟨S,fun R inc L _ f => ?_⟩
      obtain ⟨w,e,act⟩ := h R inc
      exact ⟨w,e,_,act L f,le⟩
    | program m =>
      obtain ⟨_,_,r,out,le⟩ := small
      obtain ⟨U,act⟩ := replay_stock r {q} (by simpa using out)
      refine ⟨U,fun R inc L _ f => ?_⟩
      obtain ⟨T,prog,get⟩ := act R inc L f
      obtain ⟨w,e,hw⟩ := get q (mem_singleton_self _)
      exact ⟨w,e,T,_,prog,hw,le⟩
  obtain ⟨S,h⟩ := run
  refine ⟨S ∪ inverses (q - over K p),fun R inc L _ f => ?_⟩
  obtain ⟨w,e,ok⟩ := h R (fun _ hx => inc (mem_union_left _ hx)) L f
  have orig : MvPolynomial.map R.val.toRingHom (w - over R p) = q - over K p := by
    rw [map_sub,e,map_over]
  have kept := preserve f (w - over R p) (by
    rw [orig]
    exact fun _ hx => inc (mem_union_right _ hx))
  rw [orig,map_sub,map_over] at kept
  exact ⟨_,ok,kept⟩

/-- The chosen finite field is common to the entire finite set of tasks. -/
theorem simultaneous {J : Type} [Fintype J] {V : J → Type}
    (p : ∀ j, MvPolynomial (V j) ℤ) (M : J → Model) (b : J → ℕ)
    (q : ∀ j, MvPolynomial (V j) K) (h : ∀ j, feasible (M j) (q j) (b j))
    (extra : Finset K) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (u : ∀ j, MvPolynomial (V j) L),
      (∀ j, feasible (M j) (u j) (b j) ∧ (u j - over L (p j)).support =
        (q j - over K (p j)).support) ∧
      ∃ (R : Subalgebra ℤ K) (_ : (↑extra : Set K) ⊆ R), Nonempty (R →+* L) := by
  choose S act using fun j => localize (h j) (p j)
  let T := extra ∪ univ.biUnion S
  let R := Algebra.adjoin ℤ (↑T : Set K)
  have inc : (↑T : Set K) ⊆ R := Algebra.subset_adjoin
  let : Algebra.FiniteType ℤ R := Algebra.FiniteType.adjoin_of_finite T.finite_toSet
  obtain ⟨L,field,fin,⟨f⟩⟩ := residue R
  have each (j : J) := act j R (fun _ hx =>
    inc (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hx⟩))) L f
  choose u hu using each
  exact ⟨L,field,fin,u,hu,R,fun _ hx => inc (mem_union_left _ hx),⟨f⟩⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
