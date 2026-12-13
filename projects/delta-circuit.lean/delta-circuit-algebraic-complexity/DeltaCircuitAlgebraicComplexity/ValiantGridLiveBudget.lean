import DeltaCircuitAlgebraicComplexity.ValiantGridTrimmedTests

/-! An exact budget for every admissible split of the same total power.
Only the two live endpoints per wire enter the selector exponent. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d m n k : ℕ} {K : Type} [Field K] {q γ η : ℝ}

theorem live_payment (hq : 0 < q) :
    q^(2*d*m) * Real.exp ((2*d-γ)*((m+n:ℕ):ℝ)) ≤ Real.exp ((2*d-η)*n) ↔
    (2*d*(1+Real.log q)-γ)*m ≤ (γ-η)*n := by
  conv_lhs => lhs; lhs; rw [← Real.exp_log hq]
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  push_cast
  constructor <;> intro h <;> linarith only [h]

theorem discounted.test_live (h : discounted d K γ (m+n) k) (hd : 0 < d)
    (bit : Single 1 (allBit d K) q) (room : (2*d*(1+Real.log q)-γ)*m ≤ (γ-η)*n)
    (few : ∀ j < k, ¬ discounted d K η n j) :
    TestedPair (copies (fullBlock d K) m) (copies (fullBlock d K) n) k
      (Real.exp ((2*d-γ)*((m+n:ℕ):ℝ))) (Real.exp ((2*d-η)*n)) := by
  let z := fullBlock d K
  let x := copies z m
  let y := copies z n
  let := x.finite
  let := y.finite
  have pair := UnderCap.local_image h (copies_split z m n)
  obtain ⟨f,sum,w⟩ := Capped.indexed (A := x.alphabet × y.alphabet)
    (f := tensor x.data y.data) pair
  exact tested_of_rows sum w (power_rows K d m) bit (.inr (⟨0,hd⟩,true))
    ((live_payment bit.pos).mpr room) few

theorem all_live_splits (a : ∃ j, recurring d K j) (hd : 0 < d) :
    ∃ k ≥ 2, ∃ γ : ℝ, 0 < γ ∧ ∃ q : ℝ, Single 1 (allBit d K) q ∧
    ∀ η : ℝ, 0 < η → η < γ → ∃ M : ℕ, ∀ N : ℕ, ∃ j ≥ N,
      discounted d K γ j k ∧ ∀ m n : ℕ, m+n = j → M ≤ n →
      (2*d*(1+Real.log q)-γ)*m ≤ (γ-η)*n →
      TestedPair (copies (fullBlock d K) m) (copies (fullBlock d K) n) k
        (Real.exp ((2*d-γ)*j)) (Real.exp ((2*d-η)*n)) := by
  classical
  obtain ⟨γ,pos,all⟩ := Nat.find_spec a
  obtain ⟨j,hj,cheap⟩ := all 1
  obtain ⟨q,bit⟩ := global_tag K hd
  refine ⟨Nat.find a,cheap.two_le pos hj,γ,pos,q,bit,?_⟩
  intro η hp _
  obtain ⟨M,stop⟩ := smaller_eventually (d := d) (K := K) (k := Nat.find a) hp
    (fun _ hj => Nat.find_min a hj)
  refine ⟨M,?_⟩
  intro N
  obtain ⟨j,high,h⟩ := all N
  refine ⟨j,high,h,?_⟩
  rintro m n rfl big room
  exact h.test_live hd bit room (stop n big)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
