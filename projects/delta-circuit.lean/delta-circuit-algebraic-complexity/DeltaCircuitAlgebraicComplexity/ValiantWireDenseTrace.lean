import DeltaCircuitAlgebraicComplexity.ValiantWireReciprocalRow
import DeltaCircuitAlgebraicComplexity.ValiantWireTraceScale

/-! Impose all load thresholds on one row of the same optimal
decomposition on which every weighted trace test is available. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset Digits
open scoped Classical

variable {K L E : Type} [Field K] [Field L] [Fintype E] {k m w p : ℕ}

def Room (E : Type) [Fintype E] (w p : ℕ) :=
  (2^denominator E)^(denominator E*p) ≤ w

theorem common_room (h : 8*k+1 ≤ m) (W : ℕ) :
    ∃ w > W, ∃ t, FitsBoth k m w t ∧ Room (Fin (wireCount m)) w (8*k+1) := by
  obtain ⟨w,hw,t,fit⟩ := common_scale h
    (max W ((2^denominator (Fin (wireCount m)))^(denominator (Fin (wireCount m))*(8*k+1))))
  exact ⟨w,(le_max_left _ _).trans_lt hw,t,fit,(le_max_right _ _).trans hw.le⟩

def DenseTrace (L E : Type) [Field L] [Fintype E] (m w p : ℕ) (o : Input E w) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : I → Ends E Bool) (u v : I → Table E L w),
    Fintype.card I < w^p ∧ Least m o a u v ∧
    (∃ i, budgetAt (reciprocalWeight a) (a i) ≤ denominator E * p ∧
      ∀ r, crossings (a i) ≤ r*p + crowded r a i) ∧
    ∀ g : Ends E Bool → L, ∃ φ : Table E L w →ₗ[L] L,
      (∀ i j, a i = a j → φ (piece (a i) o (u i) (v j)) = if i = j then g (a i) else 0) ∧
      φ (agree L) = ∑ i, g (a i)

theorem dense_trace [IsAlgClosed L] (f : K →+* L) (room : Room E w p)
    {b : ℕ} (small : b < w^p) (sum : WireSum K E m w b) (o : Input E w) :
    DenseTrace L E m w p o := by
  obtain ⟨I,fi,a,u,v,le,opt,test⟩ := trace_budget f sum o
  have h : Realizes L a o := ⟨u,v,opt.total⟩
  obtain ⟨i,cost⟩ := h.reciprocal_row room (le.trans_lt small)
  exact ⟨I,fi,a,u,v,le.trans_lt small,opt,⟨i,cost,all_levels cost⟩,test⟩

theorem dense_first_two (K : Type) [Field K]
    (hard : ∀ N : ℕ, ∃ k ≥ N, ∃ m w t, FitsBoth k m w t ∧
      Room (Fin (wireCount m)) w (8*k+1) ∧
      ∃ o : Input (Fin (wireCount m)) w,
        ¬ DenseTrace (AlgebraicClosure K) (Fin (wireCount m)) m w (8*k+1) o) :
    VF K ⊂ VBP K ∧ VBP K ⊂ VP K := by
  apply FiniteObstructions.first_two
  intro N
  obtain ⟨k,hk,m,w,t,fit,room,o,no⟩ := hard N
  refine ⟨k,hk,m,w,t,fit,?_⟩
  rintro ⟨b,small,sum⟩
  exact no (dense_trace (algebraMap K (AlgebraicClosure K)) room small sum o)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
