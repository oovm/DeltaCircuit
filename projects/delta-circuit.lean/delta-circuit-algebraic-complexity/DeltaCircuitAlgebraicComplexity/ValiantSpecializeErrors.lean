import DeltaCircuitAlgebraicComplexity.ValiantSpecializeTree

/-! A finite field can preserve every correct and every incorrect coefficient in the same formula. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
open MvPolynomial Finset
open scoped Classical

variable {σ K L : Type} [Field K] [Field L]

def over (R : Type) [CommRing R] (p : MvPolynomial σ ℤ) :=
  MvPolynomial.map (Int.castRingHom R) p

theorem map_over {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (p : MvPolynomial σ ℤ) : MvPolynomial.map f (over R p) = over S p := by
  unfold over
  rw [MvPolynomial.map_map,Subsingleton.elim (f.comp (Int.castRingHom R)) (Int.castRingHom S)]

def inverses (p : MvPolynomial σ K) : Finset K :=
  p.support.image fun d => (p.coeff d)⁻¹

theorem preserve {R : Subalgebra ℤ K} (f : R →+* L) (q : MvPolynomial σ R)
    (inv : (↑(inverses (MvPolynomial.map R.val.toRingHom q)) : Set K) ⊆ R) :
    (MvPolynomial.map f q).support = (MvPolynomial.map R.val.toRingHom q).support := by
  have inj : Function.Injective R.val.toRingHom := fun _ _ h => Subtype.ext h
  refine Subset.antisymm ?_ ?_
  · rw [support_map_of_injective _ inj]
    exact support_map_subset _ _
  · intro d hd
    have member : ((MvPolynomial.map R.val.toRingHom q).coeff d)⁻¹ ∈ R :=
      inv (mem_image.mpr ⟨d,hd,rfl⟩)
    let y : R := ⟨_,member⟩
    have eq : q.coeff d * y = 1 := by
      apply inj
      rw [map_mul,map_one,← coeff_map]
      exact mul_inv_cancel₀ (mem_support_iff.mp hd)
    rw [mem_support_iff,coeff_map]
    exact left_ne_zero_of_mul (show f (q.coeff d) * f y ≠ 0 by rw [← map_mul,eq,map_one]; exact one_ne_zero)

theorem specialize {q : MvPolynomial σ K} {s : ℕ} (tr : Tree q s)
    (p : MvPolynomial σ ℤ) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (u : MvPolynomial σ L),
      Tree u s ∧ (u - over L p).support = (q - over K p).support := by
  obtain ⟨S,h⟩ := replay tr
  let T := S ∪ inverses (q - over K p)
  let R := Algebra.adjoin ℤ (↑T : Set K)
  have inc : (↑T : Set K) ⊆ R := Algebra.subset_adjoin
  let : Algebra.FiniteType ℤ R := Algebra.FiniteType.adjoin_of_finite T.finite_toSet
  obtain ⟨w,e,run⟩ := h R (fun _ hx => inc (mem_union_left _ hx))
  obtain ⟨L,field,fin,⟨f⟩⟩ := residue R
  have orig : MvPolynomial.map R.val.toRingHom (w - over R p) = q - over K p := by
    rw [map_sub,e,map_over]
  have kept := preserve f (w - over R p) (by
    rw [orig]
    exact fun _ hx => inc (mem_union_right _ hx))
  rw [orig,map_sub,map_over] at kept
  exact ⟨L,field,fin,_,run L f,kept⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
