import DeltaCircuitAlgebraicComplexity.ValiantSpecializeGate

/-! A uniform bound on formula gates survives passage to a common field. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
open MvPolynomial Finset
open scoped Classical

open Filter

variable {F : ℕ → Type} [∀ i, Field (F i)] {K σ : Type} [Field K]
  {q : ∀ i, MvPolynomial σ (F i)} {s : ℕ}

theorem split_formula {p : MvPolynomial σ K} (h : Formula p s) :
    Atom p ∨ ∃ g : Op × Fin s × Fin s, ∃ z : MvPolynomial σ K × MvPolynomial σ K,
      g.2.1.val + g.2.2.val + 1 ≤ s ∧ Formula z.1 g.2.1.val ∧ Formula z.2 g.2.2.val ∧
        p = g.1.eval z.1 z.2 := by
  obtain ⟨_,tr,le⟩ := h
  cases tr with
  | leaf h => exact .inl h
  | @add p r i j l k =>
    exact .inr ⟨(.plus,⟨i,by omega⟩,⟨j,by omega⟩),(p,r),le,⟨_,l,le_rfl⟩,⟨_,k,le_rfl⟩,rfl⟩
  | @sub p r i j l k =>
    exact .inr ⟨(.minus,⟨i,by omega⟩,⟨j,by omega⟩),(p,r),le,⟨_,l,le_rfl⟩,⟨_,k,le_rfl⟩,rfl⟩
  | @mul p r i j l k =>
    exact .inr ⟨(.times,⟨i,by omega⟩,⟨j,by omega⟩),(p,r),le,⟨_,l,le_rfl⟩,⟨_,k,le_rfl⟩,rfl⟩

theorem join_formula {p r : MvPolynomial σ K} {a b : ℕ} (o : Op)
    (hp : Formula p a) (hr : Formula r b) (le : a+b+1 ≤ s) : Formula (o.eval p r) s := by
  obtain ⟨i,l,hi⟩ := hp
  obtain ⟨j,k,hj⟩ := hr
  refine ⟨i+j+1,?_,by omega⟩
  cases o with
  | plus => exact .add l k
  | minus => exact .sub l k
  | times => exact .mul l k

theorem track_formula [Finite σ] (φ : (∀ i, F i) →+* K)
    (h : ∀ᶠ i in large, Formula (q i) s) : ∃ p, Formula p s ∧ Tracks φ p q := by
  induction s using Nat.strong_induction_on generalizing q with
  | ind s ih =>
    rcases Ultrafilter.eventually_or.mp (h.mono fun _ hi => split_formula hi) with ha | hg
    · obtain ⟨p,hp,tr⟩ := track_atom φ ha
      exact ⟨p,⟨_,.leaf hp,Nat.zero_le _⟩,tr⟩
    obtain ⟨⟨o,x,y⟩,ho⟩ := Ultrafilter.eventually_exists_iff.mp hg
    obtain ⟨z,hz⟩ := pick ho
    obtain ⟨p,hp,tp⟩ := ih x.val x.isLt (q := fun i => (z i).1) (hz.mono fun _ e => e.2.1)
    obtain ⟨r,hr,tr⟩ := ih y.val y.isLt (q := fun i => (z i).2) (hz.mono fun _ e => e.2.2.1)
    obtain ⟨_,e⟩ := hz.exists
    exact ⟨_,join_formula o hp hr e.1,tp.join tr o (hz.mono fun _ v => v.2.2.2)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
