import DeltaCircuitAlgebraicComplexity.ValiantCrossSurvivingEntry

/-! Over some extension field a bilinear map with too few outputs vanishes on a nonzero pair. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

namespace Bilinear

open MvPolynomial

variable {K I Q : Type} [Field K]

variable {S : Type} [Fintype I] [Fintype Q]

def form (D : I → Matrix S Q K) (s : S) : Coords K I Q :=
  ∑ i, ∑ j, algebraMap K (Coords K I Q) (D i s j) * entry i j

theorem form_mem (D : I → Matrix S Q K) (s : S) :
    form D s ∈ cut K Finset.univ := by
  apply Ideal.sum_mem
  intro i _
  apply Ideal.sum_mem
  intro j _
  exact Ideal.mul_mem_left _ _ ((entry_cut _ i j).mpr (Or.inl (Finset.mem_univ _)))

/-- A nonzero product entry supplies a nonzero column and row.
Their outer product is a common scalar multiple of all the entries. -/
theorem extract {E : Type} [Field E] (D : I → Matrix S Q K)
    (g : Coords K I Q →+* E) (a : I) (b : Q)
    (alive : g (entry a b) ≠ 0) (kill : ∀ s, g (form D s) = 0) :
    ∃ (w : I → E) (x : Q → E), w ≠ 0 ∧ x ≠ 0 ∧
      (∑ i, w i • (D i).map (g.comp (algebraMap K (Coords K I Q)))) *ᵥ x = 0 := by
  let w (i : I) := g (entry i b)
  let x (j : Q) := g (entry a j)
  refine ⟨w,x,fun h => alive (congrFun h a),fun h => alive (congrFun h b),?_⟩
  funext s
  rw [Matrix.sum_mulVec,Finset.sum_apply]
  have e : (∑ i, ((w i • (D i).map (g.comp (algebraMap K (Coords K I Q)))) *ᵥ x) s) =
      g (form D s) * g (entry a b) := by
    simp only [form,map_sum,map_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec,dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    change w i * g (algebraMap K (Coords K I Q) (D i s j)) * x j = _
    have m := congrArg g (minor (K := K) i a j b)
    rw [map_mul,map_mul] at m
    unfold w x
    rw [mul_comm (g (entry i b)),mul_assoc,m,← mul_assoc]
  rw [e,kill,zero_mul,Pi.zero_apply]

theorem prime_field {A : Type} [CommRing A] (p : Ideal A) [p.IsPrime] :
    ∃ (E : Type) (_ : Field E) (g : A →+* E), ∀ y, g y = 0 ↔ y ∈ p := by
  let E := FractionRing (A ⧸ p)
  let g : A →+* E := (algebraMap (A ⧸ p) E).comp (Ideal.Quotient.mk p)
  refine ⟨E,inferInstance,g,fun y => ?_⟩
  change algebraMap (A ⧸ p) E (Ideal.Quotient.mk p y) = 0 ↔ _
  rw [map_eq_zero_iff _ (IsFractionRing.injective (A ⧸ p) E),Ideal.Quotient.eq_zero_iff_mem]

theorem zero_pair [Fintype S] (D : I → Matrix S Q K) (a : I) (b : Q)
    (few : Fintype.card S < Fintype.card I + Fintype.card Q - 1) :
    ∃ (E : Type) (_ : Field E) (f : K →+* E) (w : I → E) (x : Q → E),
      w ≠ 0 ∧ x ≠ 0 ∧ (∑ i, w i • (D i).map f) *ᵥ x = 0 := by
  obtain ⟨p,hp,kill,i,j,nz⟩ := surviving_entry a b (form D) (form_mem D) few
  let _ : p.IsPrime := hp
  obtain ⟨E,inst,g,zero⟩ := prime_field p
  exact ⟨E,inst,g.comp (algebraMap K (Coords K I Q)),
    extract D g i j (mt (zero _).mp nz) (fun s => (zero _).mpr (kill s))⟩

end Bilinear

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
