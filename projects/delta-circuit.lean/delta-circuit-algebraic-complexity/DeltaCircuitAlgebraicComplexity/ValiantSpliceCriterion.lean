import DeltaCircuitAlgebraicComplexity.ValiantSpliceScale
import DeltaCircuitAlgebraicComplexity.ValiantChainComplete

/-! Consequences of a polynomial formula for the complete chain.
The same polynomial exponent works for all requested fault counts. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live
open Finset

variable {K : Type} [Field K]

def Consistent (d t : ℕ) {Q : Type} (a b : Q) (f : Index d t → Input Q → K) : Prop :=
  (∀ e, target K (List.range (d+1)) a b e = ∑ i, f i e) ∧
  (∀ i c, BlockCut.Respects c (design i).blocks →
    Separated (view a b d c (f i)) (2^(design i).bits))

def Persistent (K : Type) [Field K] (d m k w t : ℕ) : Prop :=
  (∃ c, Admits d m t c) ∧
  ∀ a b : Fin w, ∃ f : Index d t → Input (Fin w) → K, Consistent d t a b f ∧
    ∀ c, Admits d m t c → SharedError d m (8*k+1) a b f c

theorem persistent_of_small (small : Chain.family K ∈ VF K) :
    ∃ k : ℕ, ∀ d m W : ℕ, 8*k < m → m ≤ d → 2^m < 2*(d+1) →
      ∃ w t : ℕ, W < w ∧ allowance d t * m.choose (8*k+1) < w^(8*k+1) ∧
        Persistent K d m k w t := by
  obtain ⟨_,A,k,form⟩ := Chain.collapse small (Path.family_in_vbp K)
  refine ⟨k,fun d m W hm hd long => ?_⟩
  obtain ⟨w,t,wide,fits,few⟩ := scale A k d m W
  refine ⟨w,t,wide,few,assignments t long,fun a b => ?_⟩
  obtain ⟨_,tr,cost⟩ := Path.project_formula (branch K (List.range (d+1)) a b) (form _)
  have h : Formula (entry K (List.range (d+1)) a b) (2^t) := ⟨_,tr,cost.trans fits⟩
  obtain ⟨_,f,eq,low,bad⟩ := formula_buckets h long hm hd (by rwa [Fintype.card_fin])
  exact ⟨f,⟨eq,low⟩,bad⟩

/-- A sufficient obstruction. No sparsity of the summands is assumed. -/
theorem separation_of_obstruction (K : Type) [Field K]
    (hard : ∀ k : ℕ, ∃ d m W : ℕ, 8*k < m ∧ m ≤ d ∧ 2^m < 2*(d+1) ∧
      ∀ w t : ℕ, W < w → allowance d t * m.choose (8*k+1) < w^(8*k+1) →
        ¬ Persistent K d m k w t) :
    VF K ⊂ VBP K := by
  apply (Chain.separation_iff K).mpr
  intro small
  obtain ⟨k,all⟩ := persistent_of_small small
  obtain ⟨d,m,W,hm,hd,long,no⟩ := hard k
  obtain ⟨w,t,wide,few,bad⟩ := all d m W hm hd long
  exact no w t wide few bad

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live
