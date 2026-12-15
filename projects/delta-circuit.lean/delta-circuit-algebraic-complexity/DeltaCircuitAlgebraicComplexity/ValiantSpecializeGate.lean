import DeltaCircuitAlgebraicComplexity.ValiantSpecializeLimit

/-! Finite choices stabilize on a large set while field constants remain free to vary. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
open MvPolynomial Finset
open scoped Classical

open Filter

variable {F : ℕ → Type} [∀ i, Field (F i)] {K σ : Type} [Field K]
  {φ : (∀ i, F i) →+* K} {p r : MvPolynomial σ K}
  {q t z : ∀ i, MvPolynomial σ (F i)}

theorem pick {A : ℕ → Type} [∀ i, Nonempty (A i)] {P : ∀ i, A i → Prop}
    (h : ∀ᶠ i in large, ∃ x, P i x) : ∃ f : ∀ i, A i, ∀ᶠ i in large, P i (f i) :=
  ⟨fun i => Classical.epsilon (P i),h.mono fun _ e => Classical.epsilon_spec e⟩

theorem track_atom [Finite σ] (φ : (∀ i, F i) →+* K)
    (h : ∀ᶠ i in large, Atom (q i)) : ∃ p, Atom p ∧ Tracks φ p q := by
  unfold Atom at h
  rcases Ultrafilter.eventually_or.mp h with hc | hx
  · obtain ⟨c,eq⟩ := pick hc
    refine ⟨C (φ c),.inl ⟨_,rfl⟩,C c,map_C _ _,?_⟩
    exact eq.mono fun i hi => by rw [map_C,hi]; rfl
  · obtain ⟨x,eq⟩ := Ultrafilter.eventually_exists_iff.mp hx
    refine ⟨X x,.inr ⟨_,rfl⟩,X x,map_X _ _,?_⟩
    exact eq.mono fun i hi => by rw [map_X,hi]

inductive Op
  | plus | minus | times

instance : Fintype Op where
  elems := {.plus,.minus,.times}
  complete o := by cases o <;> simp

def Op.eval {R : Type} [CommRing R] (o : Op) (p r : MvPolynomial σ R) :=
  match o with
  | .plus => p + r
  | .minus => p - r
  | .times => p * r

theorem Op.map_eval {R S : Type} [CommRing R] [CommRing S] (o : Op) (f : R →+* S)
    (u v : MvPolynomial σ R) :
    MvPolynomial.map f (o.eval u v) = o.eval (MvPolynomial.map f u) (MvPolynomial.map f v) := by
  cases o <;> simp only [eval,map_add,map_sub,map_mul]

theorem Tracks.join (hp : Tracks φ p q) (hr : Tracks φ r t) (o : Op)
    (h : ∀ᶠ i in large, z i = o.eval (q i) (t i)) : Tracks φ (o.eval p r) z := by
  obtain ⟨u,rfl,hu⟩ := hp
  obtain ⟨v,rfl,hv⟩ := hr
  refine ⟨o.eval u v,o.map_eval _ _ _,?_⟩
  exact (hu.and (hv.and h)).mono fun i hi => by rw [o.map_eval,hi.1,hi.2.1,hi.2.2]

end DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
