import DeltaCircuitAlgebraicComplexity.ValiantCrossProductHeight

/-! Use Krull height in the product coordinate ring to keep a nonzero entry at a prime. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

namespace Bilinear

open MvPolynomial

variable {K I Q : Type} [Field K]

variable [Fintype I] [Fintype Q]

/-- A prime below the vertex which kills every product is the vertex.
The polynomial presentation avoids choosing representatives in a quotient. -/
theorem vertex_le (p : Ideal (Coords K I Q)) (h : ∀ i j, entry i j ∈ p) :
    cut K (Finset.univ : Finset (I ⊕ Q)) ≤ p := by
  let r := (products K I Q).rangeRestrict
  let v : MvPolynomial (I × Q) K →ₐ[K] K := aeval (fun _ => 0)
  let incl : K →ₐ[K] MvPolynomial (I ⊕ Q) K := Algebra.ofId _ _
  let proj : K →ₐ[K] (Coords K I Q ⧸ p) := Algebra.ofId _ _
  have h₁ : (mask K Finset.univ).comp (products K I Q) = incl.comp v := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i,j⟩
    simp [products,mask_X,v]
  have h₂ : (Ideal.Quotient.mkₐ K p).comp r = proj.comp v := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i,j⟩
    rw [AlgHom.comp_apply,AlgHom.comp_apply,show v (X (i,j)) = 0 by simp [v],map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h i j)
  intro f hf
  obtain ⟨g,rfl⟩ := (products K I Q).rangeRestrict_surjective f
  rw [mem_cut] at hf
  have hv : incl (v g) = 0 := (DFunLike.congr_fun h₁ g).symm.trans hf
  have vg : v g = 0 := incl.injective (hv.trans (map_zero incl).symm)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact (DFunLike.congr_fun h₂ g).trans (by rw [AlgHom.comp_apply,vg,map_zero])

/-- Fewer than M + q - 1 equations through the origin leave at least
one product nonzero modulo a prime containing the equations. -/
theorem surviving_entry {S : Type} [Fintype S] (a : I) (b : Q)
    (f : S → Coords K I Q) (hf : ∀ k, f k ∈ cut K Finset.univ)
    (few : Fintype.card S < Fintype.card I + Fintype.card Q - 1) :
    ∃ p : Ideal (Coords K I Q), p.IsPrime ∧ (∀ k, f k ∈ p) ∧ ∃ i j, entry i j ∉ p := by
  have le : Ideal.span (Set.range f) ≤ cut K Finset.univ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact hf k
  obtain ⟨p,hp,below⟩ := Ideal.exists_minimalPrimes_le le
  refine ⟨p,hp.1.1,fun k => hp.1.2 (Ideal.subset_span (Set.mem_range_self k)),?_⟩
  by_contra! kill
  have eq := le_antisymm below (vertex_le p kill)
  have high := vertex_height (K := K) a b
  have low := Ideal.height_le_ncard_of_mem_minimalPrimes_span (Set.finite_range f) hp
  rw [eq] at low
  have bound : Fintype.card I + Fintype.card Q - 1 ≤ (Set.range f).ncard := by
    exact_mod_cast high.trans low
  have card : (Set.range f).ncard ≤ Fintype.card S := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (Set.finite_univ)).trans (by rw [Set.ncard_univ,Nat.card_eq_fintype_card])
  omega

end Bilinear

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
