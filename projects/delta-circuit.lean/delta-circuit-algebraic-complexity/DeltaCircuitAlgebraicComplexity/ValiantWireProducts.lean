import DeltaCircuitAlgebraicComplexity.ValiantWireCommonScale

/-! Flatten all subranks to one finite list of local products, with no charge for cancellation. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset
open scoped Classical

variable {K E Q : Type} [Field K] {m w b : ℕ}

theorem splice_same (c : Ends E Bool) (z : Ends E Q) : splice c z z = z := by
  ext <;> simp [splice]

theorem splice_left (c : Ends E Bool) (x y z : Ends E Q) :
    splice c (splice c x y) z = splice c x z := by
  ext <;> simp [splice] <;> split <;> simp_all

theorem splice_right (c : Ends E Bool) (x y z : Ends E Q) :
    splice c x (splice c y z) = splice c x z := by
  ext <;> simp [splice] <;> split <;> simp_all

/-- Both factors are evaluated on the specified side and the same frozen
background. Only quadratic equations with right sides zero or one remain. -/
def Products (K E : Type) [Field K] [Fintype E] (m w b : ℕ) (o : Ends E (Fin w)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (c : I → Ends E Bool)
    (u v : I → Ends E (Fin w) → K),
    Fintype.card I ≤ b ∧ (∀ i, m ≤ crossings (c i)) ∧
    ∀ z, agree K z = ∑ i, u i (splice (c i) z o) * v i (splice (c i) o z)

theorem products_iff [Fintype E] (o : Ends E (Fin w)) :
    Products K E m w b o ↔ WireSum K E m w b := by
  constructor
  · rintro ⟨I,fi,c,u,v,card,wide,eq⟩
    refine ⟨I,fi,c,fun i z => u i (splice (c i) z o) * v i (splice (c i) o z),
      fun _ => 1,wide,?_,eq,by simpa using card⟩
    intro i
    simp only [splice_left,splice_right]
    exact Separated.single _ _
  · rintro ⟨I,fi,c,g,r,wide,low,eq,cost⟩
    choose A fa u v card sep using low
    let : ∀ i, Fintype (A i) := fa
    refine ⟨Σ i, A i,inferInstance,fun j => c j.1,fun j => u j.1 j.2,fun j => v j.1 j.2,
      ?_,fun j => wide j.1,fun z => ?_⟩
    · simpa only [Fintype.card_sigma,card] using cost
    · rw [eq,Fintype.sum_sigma]
      refine sum_congr rfl fun i _ => ?_
      have e := sep i (splice (c i) z o) (splice (c i) o z)
      simpa only [splice_left,splice_right,splice_same] using e

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
