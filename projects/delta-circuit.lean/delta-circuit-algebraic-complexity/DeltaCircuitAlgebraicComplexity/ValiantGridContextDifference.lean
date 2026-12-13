import DeltaCircuit.ContextCost
import DeltaCircuitAlgebraicComplexity.ValiantGridPairRefill

/-! Under arbitrary additive continuations, the replacement budget is
exactly the capped decomposition cost of the ordinary difference. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open ContextCost
variable {d k : ℕ} {K A : Type} [Field K] [Fintype A] {B P : ℝ}
  {x y : Tensor (Arena d) A K} {f : Fin k → Tensor (Arena d) A K}

def additiveTest (B : ℝ) (t x : Tensor (Arena d) A K) (n : ℕ) :=
  ∃ j ≤ n, Capped d K 1 A B (t+x) j

theorem replacement_iff_difference :
    Replaces (additiveTest B) x y k ↔ ∃ j ≤ k, Capped d K 1 A B (y-x) j := by
  constructor
  · intro h
    have zero : additiveTest B (-x) x 0 := ⟨0,le_rfl,by rw [neg_add_cancel]; exact .zero⟩
    obtain ⟨j,le,a⟩ := h (-x) 0 zero
    rw [add_comm,← sub_eq_add_neg] at a
    exact ⟨j,by simpa using le,a⟩
  · rintro ⟨j,le,a⟩ t n ⟨i,hi,b⟩
    have sum := b.plus a
    rw [show t+x+(y-x) = t+y by abel] at sum
    exact ⟨i+j,Nat.add_le_add hi le,sum⟩

theorem difference_iff_prices :
    (∃ j ≤ k, Capped d K 1 A B (y-x) j) ↔
      ∀ t cap, price (additiveTest B) t y cap ≤ price (additiveTest B) t x cap + k := by
  rw [← replacement_iff_difference]
  apply replaces_iff_prices
  rintro t w n m le ⟨j,hj,test⟩
  exact ⟨j,hj.trans le,test⟩

theorem Essential.nested (h : Essential B f) (w : ∀ i, Within 1 P (f i)) (le : P ≤ B)
    {s t : Finset (Fin k)} (sub : s ⊆ t) (m : ℕ) :
    Replaces (additiveTest B) (∑ i ∈ s, f i) (∑ i ∈ t, f i) m ↔ (t \ s).card ≤ m := by
  rw [replacement_iff_difference,← Finset.sum_sdiff_eq_sub sub]
  constructor
  · rintro ⟨j,hj,a⟩
    exact (le_of_not_gt (fun lt => h _ j lt a)).trans hj
  · exact fun bound => ⟨_,bound,within_sum w le _⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
