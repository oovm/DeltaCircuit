import DeltaCircuitAlgebraicComplexity.ValiantSpecializeErrors

/-! Only finitely many polynomials from the pool are needed by the next gate and the requested outputs. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
open MvPolynomial Finset
open scoped Classical

variable {σ K L : Type} [Field K] [Field L] {m : Mode} {n : ℕ}

abbrev Stock (m : Mode) (S : Pool σ K) (n : ℕ) :=
  Budget.Run (Step m) {p | Atom p} S n

def Demand (m : Mode) (D : Finset (MvPolynomial σ K)) (n : ℕ) : Prop :=
  ∃ U : Finset K, ∀ R : Subalgebra ℤ K, (↑U : Set K) ⊆ R →
    ∀ (L : Type) [Field L] (f : R →+* L), ∃ T : Pool σ L,
      Stock m T n ∧ ∀ p ∈ D, ∃ u : MvPolynomial σ R,
        MvPolynomial.map R.val.toRingHom u = p ∧ MvPolynomial.map f u ∈ T

theorem atom_replay {R : Subalgebra ℤ K} {u : MvPolynomial σ R} (f : R →+* L)
    (old : Atom (MvPolynomial.map R.val.toRingHom u)) :
    Atom (MvPolynomial.map f u) := by
  have inj : Function.Injective R.val.toRingHom := fun _ _ h => Subtype.ext h
  have lift := MvPolynomial.map_injective (σ := σ) R.val.toRingHom inj
  rcases old with ⟨c,h⟩ | ⟨x,h⟩
  · have eq : R.val.toRingHom (u.coeff 0) = c := by rw [← coeff_map,h]; simp
    have same : u = C (u.coeff 0) := lift (by rw [map_C,eq,h])
    exact .inl ⟨_,by rw [same,map_C]⟩
  · have same : u = X x := lift (by rw [map_X,h])
    exact .inr ⟨x,by rw [same,map_X]⟩

theorem initial (m : Mode) (D : Finset (MvPolynomial σ K)) (atoms : ∀ p ∈ D, Atom p) :
    Demand m D 0 := by
  refine ⟨D.image (fun p => p.coeff 0),fun R inc L _ f =>
    ⟨_,.initial,fun p hp => ?_⟩⟩
  rcases atoms p hp with ⟨c,rfl⟩|⟨x,rfl⟩
  · have hc : c ∈ R := inc (mem_image.mpr ⟨_,hp,by simp⟩)
    exact ⟨C ⟨c,hc⟩,by rw [map_C]; rfl,Or.inl ⟨_,map_C f _⟩⟩
  · exact ⟨X x,map_X _ _,Or.inr ⟨x,map_X f x⟩⟩

theorem follow {S : Pool σ K} {x y z : MvPolynomial σ K}
    (ih : ∀ D : Finset (MvPolynomial σ K), (↑D : Set _) ⊆ S → Demand m D n)
    (D : Finset (MvPolynomial σ K)) (sub : (↑D : Set _) ⊆ insert z S)
    (hx : x ∈ S) (hy : y ∈ S)
    (gate : ∀ (R : Subalgebra ℤ K) (L : Type) [Field L] (f : R →+* L)
      (T : Pool σ L) (u v : MvPolynomial σ R),
      MvPolynomial.map R.val.toRingHom u = x → MvPolynomial.map R.val.toRingHom v = y →
      MvPolynomial.map f u ∈ T → MvPolynomial.map f v ∈ T →
      ∃ w : MvPolynomial σ R, MvPolynomial.map R.val.toRingHom w = z ∧
        Step m T 1 (insert (MvPolynomial.map f w) T)) : Demand m D (n+1) := by
  let F := insert x (insert y (D.erase z))
  have prev : (↑F : Set _) ⊆ S := by
    intro a ha
    rcases mem_insert.mp ha with h|h
    · exact h.symm ▸ hx
    rcases mem_insert.mp h with h|h
    · exact h.symm ▸ hy
    obtain ⟨ne,mem⟩ := mem_erase.mp h
    exact (sub mem).resolve_left ne
  obtain ⟨U,act⟩ := ih F prev
  refine ⟨U,fun R inc L _ f => ?_⟩
  obtain ⟨T,run,read⟩ := act R inc L f
  obtain ⟨u,eu,hu⟩ := read x (by simp [F])
  obtain ⟨v,ev,hv⟩ := read y (by simp [F])
  obtain ⟨w,ew,last⟩ := gate R L f T u v eu ev hu hv
  refine ⟨_,run.extend last,fun p hp => ?_⟩
  by_cases e : p = z
  · exact ⟨w,ew.trans e.symm,Set.mem_insert ..⟩
  obtain ⟨t,et,ht⟩ := read p (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨e,hp⟩)))
  exact ⟨t,et,Set.mem_insert_of_mem _ ht⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
