import DeltaCircuitAlgebraicComplexity.ValiantGridSelector
import DeltaCircuitAlgebraicComplexity.ValiantGridIndexedSources
import DeltaCircuitAlgebraicComplexity.ValiantGridSinglePrice

/-! Merge all occurrences in each class using the class's common stock.
The final branch count is the number of classes, not the number of labels. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k n : ℕ} {K A J : Type} [Field K] [Fintype A] [Fintype J]
  {p q B : ℝ} {u x : Format (Arena d) K} {z : Fin k → Format (Arena d) K}

theorem Single.select_indices (h : Single 1 x p) (bit : Single 1 (allBit d K) q)
    (count : k ≤ 2^n) (f : Fin k → Tensor (Arena d) A K)
    (maps : ∀ i, Locally x (box (f i))) :
    Single 1 (box (∑ i, f i)) (q^n*p) := by
  rw [← List.sum_ofFn]
  apply (h.select_tree bit n).image
  apply Locally.select_sum x n _ (by simpa using count)
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact maps i

theorem Capped.finite_sum (f : J → Tensor (Arena d) A K)
    (cost : ∀ j, ∃ p, Single 1 (box (f j)) p ∧ p ≤ B) :
    Capped d K 1 A B (∑ j, f j) (Fintype.card J) := by
  classical
  suffices ∀ s : Finset J, Capped d K 1 A B (∑ j ∈ s, f j) s.card by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.card_empty]; exact .zero
  | @insert j s out ih =>
    obtain ⟨_,a,le⟩ := cost j
    rw [Finset.sum_insert out,Finset.card_insert_of_notMem out,Nat.add_comm s.card]
    exact .plus (.term a le) ih

theorem FromFamily.grouped (src : FromFamily u z) (bit : Single 1 (allBit d K) q)
    (count : k ≤ 2^n) (group : Fin k → J) (common : J → Format (Arena d) K)
    (cost : ∀ j, ∃ p, Single 1 (common j) p ∧ p ≤ B)
    (cover : ∀ i, Locally (common (group i)) (z i)) :
    UnderCap 1 u (q^n*B) (Fintype.card J) := by
  classical
  let := u.finite
  obtain ⟨f,sum,maps⟩ := src
  let v (j : J) (i : Fin k) := if group i = j then f i else 0
  have eq : (∑ j, ∑ i, v j i) = u.data := by
    rw [Finset.sum_comm]
    simpa [v] using sum
  change Capped d K 1 u.alphabet _ u.data _
  rw [← eq]
  apply Capped.finite_sum
  intro j
  obtain ⟨p,buy,le⟩ := cost j
  refine ⟨_,buy.select_indices bit count (v j) ?_,mul_le_mul_of_nonneg_left le
    (pow_pos bit.pos n).le⟩
  intro i
  by_cases h : group i = j
  · subst j
    rw [show v (group i) i = f i by simp [v]]
    exact (cover i).comp (maps i)
  · rw [show v j i = 0 by simp [v,h]]
    exact .zero_image _ _

theorem FromFamily.common_lower (src : FromFamily u z) (t : Targets d K 1 u B)
    (bit : Single 1 (allBit d K) q) (count : k ≤ 2^n)
    (buy : Single 1 x p) (cover : ∀ i, Locally x (z i)) :
    B ≤ q^n*p := by
  have merged := src.grouped bit count (fun _ => ()) (fun _ => x)
    (fun _ => ⟨_,buy,le_rfl⟩) cover
  rw [Fintype.card_unit] at merged
  exact (t.one_iff zero_lt_one).mp merged

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
