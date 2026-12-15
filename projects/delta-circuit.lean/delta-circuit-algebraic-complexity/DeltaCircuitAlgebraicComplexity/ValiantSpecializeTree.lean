import DeltaCircuitAlgebraicComplexity.ValiantSpecializeResidue

/-! Collect all constants of a single formula and replay its operations in any residue field. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
open MvPolynomial Finset
open scoped Classical

variable {σ K : Type} [Field K]

def Replay (p : MvPolynomial σ K) (n : ℕ) : Prop :=
  ∃ S : Finset K, ∀ R : Subalgebra ℤ K, (↑S : Set K) ⊆ R →
    ∃ q : MvPolynomial σ R, MvPolynomial.map R.val.toRingHom q = p ∧
    ∀ (L : Type) [Field L] (f : R →+* L), Tree (MvPolynomial.map f q) n

theorem replay {p : MvPolynomial σ K} {n : ℕ} (tr : Tree p n) : Replay p n := by
  induction tr with
  | leaf h =>
    rcases h with ⟨c,rfl⟩|⟨x,rfl⟩
    · refine ⟨{c},fun R inc => ?_⟩
      let a : R := ⟨c,inc (by simp)⟩
      refine ⟨C a,by rw [map_C]; rfl,fun L _ f => ?_⟩
      exact Tree.leaf (.inl ⟨_,map_C f a⟩)
    · exact ⟨∅,fun R _ => ⟨X x,map_X _ x,fun L _ f => Tree.leaf (.inr ⟨_,map_X f x⟩)⟩⟩
  | add _ _ hl hr =>
    obtain ⟨S,h⟩ := hl
    obtain ⟨T,g⟩ := hr
    refine ⟨S ∪ T,fun R inc => ?_⟩
    obtain ⟨u,e,hu⟩ := h R (fun _ x => inc (mem_union_left _ x))
    obtain ⟨v,d,hv⟩ := g R (fun _ x => inc (mem_union_right _ x))
    refine ⟨u+v,by rw [map_add,e,d],fun L _ f => ?_⟩
    rw [map_add]
    exact (hu L f).add (hv L f)
  | sub _ _ hl hr =>
    obtain ⟨S,h⟩ := hl
    obtain ⟨T,g⟩ := hr
    refine ⟨S ∪ T,fun R inc => ?_⟩
    obtain ⟨u,e,hu⟩ := h R (fun _ x => inc (mem_union_left _ x))
    obtain ⟨v,d,hv⟩ := g R (fun _ x => inc (mem_union_right _ x))
    refine ⟨u-v,by rw [map_sub,e,d],fun L _ f => ?_⟩
    rw [map_sub]
    exact (hu L f).sub (hv L f)
  | mul _ _ hl hr =>
    obtain ⟨S,h⟩ := hl
    obtain ⟨T,g⟩ := hr
    refine ⟨S ∪ T,fun R inc => ?_⟩
    obtain ⟨u,e,hu⟩ := h R (fun _ x => inc (mem_union_left _ x))
    obtain ⟨v,d,hv⟩ := g R (fun _ x => inc (mem_union_right _ x))
    refine ⟨u*v,by rw [map_mul,e,d],fun L _ f => ?_⟩
    rw [map_mul]
    exact (hu L f).mul (hv L f)

theorem replay_ring {p : MvPolynomial σ K} {n : ℕ} (tr : Tree p n) :
    ∃ (R : Subalgebra ℤ K) (_ : Algebra.FiniteType ℤ R) (q : MvPolynomial σ R),
      MvPolynomial.map R.val.toRingHom q = p ∧
      ∀ (L : Type) [Field L] (f : R →+* L), Tree (MvPolynomial.map f q) n := by
  obtain ⟨S,h⟩ := replay tr
  exact ⟨Algebra.adjoin ℤ (↑S : Set K),Algebra.FiniteType.adjoin_of_finite S.finite_toSet,
    h _ Algebra.subset_adjoin⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
