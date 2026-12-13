import DeltaCircuitAlgebraicComplexity.ValiantGridMinimalBranches

/-! A lower bound on the number of summands survives on every indexed
partial sum at the relaxed cap, including when the decoders cancel. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d k : ℕ} {K A : Type} [Field K] [Fintype A] {B P : ℝ}
  {x : Tensor (Arena d) A K} {f : Fin k → Tensor (Arena d) A K}

def Essential (B : ℝ) (f : Fin k → Tensor (Arena d) A K) : Prop :=
  ∀ s : Finset (Fin k), ∀ j < s.card, ¬ Capped d K 1 A B (∑ i ∈ s, f i) j

theorem within_sum (w : ∀ i, Within 1 P (f i)) (le : P ≤ B) (s : Finset (Fin k)) :
    Capped d K 1 A B (∑ i ∈ s, f i) s.card := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.card_empty]; exact .zero
  | @insert i s out ih =>
    obtain ⟨z,q,stock,hi,m⟩ := w i
    rw [Finset.sum_insert out,Finset.card_insert_of_notMem out,Nat.add_comm s.card]
    exact .plus (.term ⟨z,stock,m⟩ (hi.trans le)) ih

theorem essential_of_minimal (sum : (∑ i, f i) = x) (w : ∀ i, Within 1 P (f i))
    (le : P ≤ B) (small : ∀ j < k, ¬ Capped d K 1 A B x j) :
    Essential B f := by
  intro s j hj cheaper
  have rest := within_sum w le sᶜ
  have combine := cheaper.plus rest
  rw [Finset.sum_add_sum_compl,sum] at combine
  have total := Finset.card_add_card_compl s
  rw [Fintype.card_fin] at total
  exact small _ (by omega) combine

theorem Essential.nonzero (a : Essential B f) (s : Finset (Fin k)) (hs : s.Nonempty) :
    (∑ i ∈ s, f i) ≠ 0 := by
  intro h
  apply a s 0 (Finset.card_pos.mpr hs)
  rw [h]
  exact .zero

theorem Essential.pair_lower (a : Essential B f) {i j : Fin k} (ne : i ≠ j)
    {q : ℝ} (cheap : Single 1 (box (f i + f j)) q) : B < q := by
  by_contra! le
  apply a {i,j} 1 (by simp [ne])
  rw [Finset.sum_pair ne]
  exact .term cheap le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
