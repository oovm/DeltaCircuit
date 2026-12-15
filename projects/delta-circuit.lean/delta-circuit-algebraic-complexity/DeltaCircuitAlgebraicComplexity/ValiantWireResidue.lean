import DeltaCircuitAlgebraicComplexity.ValiantWireProducts
import DeltaCircuitAlgebraicComplexity.ValiantSpecializeCharacteristic

/-! A single finite residue field preserves every equation, orientation, and product count. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset
open scoped Classical

variable {K E : Type} [Field K] [Fintype E] {m w b : ℕ}

theorem Products.residue {o : Ends E (Fin w)} (h : Products K E m w b o) (B : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L), Products L E m w b o ∧
      (ringChar K = 0 → B < ringChar L) ∧
      (ringChar K ≠ 0 → ringChar L = ringChar K) := by
  obtain ⟨I,fi,c,u,v,card,wide,eq⟩ := h
  let entries (a : I → Ends E (Fin w) → K) := univ.image (Function.uncurry a)
  let S := insert (B.factorial : K)⁻¹ (entries u ∪ entries v)
  let R := Algebra.adjoin ℤ (↑S : Set K)
  have inc : (↑S : Set K) ⊆ R := Algebra.subset_adjoin
  let : Algebra.FiniteType ℤ R := Algebra.FiniteType.adjoin_of_finite S.finite_toSet
  obtain ⟨L,field,fin,⟨f⟩⟩ := Specialize.residue R
  let U (i : I) (x : Ends E (Fin w)) : R :=
    ⟨u i x,inc (mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨(i,x),mem_univ _,rfl⟩)))⟩
  let V (i : I) (x : Ends E (Fin w)) : R :=
    ⟨v i x,inc (mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨(i,x),mem_univ _,rfl⟩)))⟩
  refine ⟨L,field,fin,⟨I,fi,c,fun i => f ∘ U i,fun i => f ∘ V i,card,wide,?_⟩,
    fun zero => Specialize.avoid f zero B (inc (mem_insert_self ..)),?_⟩
  · intro z
    have lift : (if z.1 = z.2 then (1 : R) else 0) =
        ∑ i, U i (splice (c i) z o) * V i (splice (c i) o z) := by
      apply (show Function.Injective R.val from fun _ _ e => Subtype.ext e)
      rw [map_sum]
      simp only [map_mul,apply_ite R.val,map_one,map_zero]
      change (if z.1 = z.2 then (1 : K) else 0) =
        ∑ i, u i (splice (c i) z o) * v i (splice (c i) o z)
      by_cases hz : z.1 = z.2 <;> simpa only [agree,hz,↓reduceIte] using eq z
    have image := congrArg f lift
    by_cases hz : z.1 = z.2 <;>
      simpa only [Function.comp_apply,map_sum,map_mul,apply_ite f,map_one,map_zero,agree,hz,↓reduceIte]
        using image
  · intro nz
    have ch : (↑(ringChar K) : R) = 0 := by
      apply (show Function.Injective R.val from fun _ _ e => Subtype.ext e)
      rw [map_natCast,map_zero,ringChar.Nat.cast_ringChar]
    have div : ringChar L ∣ ringChar K := by
      rw [← ringChar.spec,← map_natCast f,ch,map_zero]
    have prime := (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right nz
    exact ((Nat.dvd_prime prime).mp div).resolve_left CharP.ringChar_ne_one

theorem WireSum.residue (h : WireSum K E m w b) (pos : 0 < w) (B : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L), WireSum L E m w b ∧
      (ringChar K = 0 → B < ringChar L) ∧
      (ringChar K ≠ 0 → ringChar L = ringChar K) := by
  let o : Ends E (Fin w) := (fun _ => ⟨0,pos⟩,fun _ => ⟨0,pos⟩)
  obtain ⟨L,field,fin,prod,big,same⟩ := ((products_iff o).mpr h).residue B
  exact ⟨L,field,fin,(products_iff o).mp prod,big,same⟩

/-- Uniform exclusion over finite fields is enough. The field produced by
specialization may depend on the entire putative decomposition. -/
theorem finite_field_test {k t : ℕ} (fit : FitsBoth k m w t)
    (hard : ∀ (L : Type) [Field L] [Finite L], ¬ Cheap L k m w) : ¬ Cheap K k m w := by
  rintro ⟨b,lt,h⟩
  obtain ⟨L,field,fin,low,_⟩ := h.residue ((Nat.zero_le m).trans_lt fit.tall) 0
  exact hard L ⟨b,lt,low⟩

theorem first_two_of_finite_fields
    (hard : ∀ N : ℕ, ∃ k ≥ N, ∃ m w t, FitsBoth k m w t ∧
      ∀ (L : Type) [Field L] [Finite L], ¬ Cheap L k m w) :
    VF K ⊂ VBP K ∧ VBP K ⊂ VP K := by
  apply FiniteObstructions.first_two
  intro N
  obtain ⟨k,hk,m,w,t,fit,exclude⟩ := hard N
  exact ⟨k,hk,m,w,t,fit,finite_field_test fit exclude⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
