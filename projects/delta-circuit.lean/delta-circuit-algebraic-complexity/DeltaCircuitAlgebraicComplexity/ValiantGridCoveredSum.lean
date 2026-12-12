import DeltaCircuitAlgebraicComplexity.ValiantGridCutCover

/-! A common upper profile suffices. The local maps can vary, and
there is no assumption on cancellation among their outputs. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Placement.Directions
variable {d k N : ℕ} {K A : Type} [Field K] [Fintype A]
  {z : Format (Arena d) K} {p B c : ℝ}

theorem Locally.cover {f : Tensor (Arena d) A K} (m : Locally z (box f)) :
    Covers z (box f) 1 := by
  let := z.finite
  change Restricts z.data f at m
  intro x t
  rw [one_mul]
  have le := Cut.monotone (Equiv.sumCompl fun i => height x i < t) m
  exact le

theorem Covers.sum {I : Type} (s : Finset I) (f : I → Tensor (Arena d) A K)
    (h : ∀ i ∈ s, Covers z (box (f i)) 1) :
    Covers z (box (∑ i ∈ s, f i)) s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x t
    rw [Finset.sum_empty,Finset.card_empty,zero_mul]
    exact (Cut.zero_value (Equiv.sumCompl fun i => height x i < t) (K := K) (A := A)).le
  | @insert i s hi ih =>
    intro x t
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,add_comm s.card,add_mul]
    let e := Equiv.sumCompl fun j => height x j < t
    exact (rank_plus (Cut.flat e (f i)) (Cut.flat e (∑ j ∈ s, f j))).trans
      (Nat.add_le_add (h i (Finset.mem_insert_self _ _) x t)
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) x t))

theorem Locally.sum_cover (f : Fin k → Tensor (Arena d) A K)
    (h : ∀ i, Locally z (box (f i))) :
    Covers z (box (∑ i, f i)) k := by
  simpa only [Finset.card_univ,Fintype.card_fin] using
    Covers.sum Finset.univ f (fun i _ => (h i).cover)

theorem mean_block (d : ℕ) (K : Type) [Field K] :
    MeanScan (fullBlock d K) (2*d) := by
  have h := (full_targets d K 1).mean zero_lt_one
  rw [Real.log_pow,Real.log_exp,div_one,one_mul,mul_comm] at h
  exact h

def Covered (d : ℕ) (K : Type) [Field K] (c : ℝ) (N : ℕ) (B : ℝ) (k : ℕ) : Prop :=
  ∃ z p, Stock d K c z p ∧ p ≤ B ∧ Covers z (copies (fullBlock d K) N) k

theorem Covered.length (h : Covered d K c N B k) (hc : 0 < c) (hk : 0 < k) :
    2 * (d:ℝ) * N ≤ c * Real.log B + d * binaryScale * Real.log k := by
  obtain ⟨z,p,stock,le,cover⟩ := h
  have m := (mean_block d K).cover_bound (stock.mean hc) hk cover
  have cmp := mul_le_mul_of_nonneg_left (Real.log_le_log stock.pos le) hc.le
  unfold binaryScale
  calc
    _ = (N:ℝ) * (2*d) := by ring
    _ ≤ _ := m
    _ ≤ c * Real.log B + (Real.log k / Real.log 2) * (2*d) := add_le_add cmp le_rfl
    _ = _ := by ring

theorem Covered.price (h : Covered d K c N B k) (hc : 0 < c) (hk : 0 < k)
    (hb : 0 < B) (scale : d * binaryScale ≤ c) :
    (Real.exp (2/c)^d)^N ≤ k*B := by
  apply block_price_of_length hc hb hk
  exact (h.length hc hk).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right scale (Real.log_nonneg (by exact_mod_cast hk))))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
