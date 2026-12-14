import DeltaCircuitAlgebraicComplexity.ValiantSweepBoth

/-! Arbitrary prescribed powers of the width for both partner tests,
with the cost of the diagonal reconstruction included. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Live

theorem read_power {w : ℕ} (wide : 4 ≤ w) (h : ℕ) :
    w^h + (readCost (w^h) + 1) ≤ w^(h*4+1) := by
  let r := w^h
  have pos : 0 < r := pow_pos (by omega) _
  have one : r^1 ≤ r^4 := Nat.pow_le_pow_right pos (by decide)
  have three : r^3 ≤ r^4 := Nat.pow_le_pow_right pos (by decide)
  have four : 1 ≤ r^4 := Nat.one_le_pow _ _ pos
  rw [pow_one] at one
  rw [pow_succ,pow_mul]
  apply le_trans _ (Nat.mul_le_mul_left (r^4) wide)
  change r + (readCost r + 1) ≤ r^4 * 4
  rw [show readCost r = r^4 + r^3 by unfold readCost; ring]
  omega

theorem collapse_both {K : Type} [Field K] (small : Chain.family K ∈ VF K) :
    ∃ k : ℕ, ∀ h d W : ℕ, let p := 8*k+1; let m := p*2+(h*4+1)
      m ≤ d → 2^m < 2*(d+1) →
        ∃ w t : ℕ, W < w ∧ allowance d t < w^p ∧
          ∀ a b : Fin w, BothTable K d m h t a b := by
  obtain ⟨_,A,k,form⟩ := Chain.collapse small (Path.family_in_vbp K)
  refine ⟨k,fun h d W hd long => ?_⟩
  obtain ⟨w,t,wide,fit,few⟩ := Live.scale A k d (8*k+1) (W+3)
  rw [Nat.choose_self,mul_one] at few
  refine ⟨w,t,by omega,few,fun a b => ?_⟩
  obtain ⟨_,tr,cost⟩ := Path.project_formula (branch K (List.range (d+1)) a b) (form _)
  have bound : Formula (entry K (List.range (d+1)) a b) (2^t) := ⟨_,tr,cost.trans fit⟩
  apply formula_both bound long hd
  rw [Fintype.card_fin,pow_add w ((8*k+1)*2),pow_mul w (8*k+1) 2]
  exact (Nat.mul_le_mul_left _ (read_power (w := w) (by omega) h)).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left few (by decide)) (pow_pos (by omega) _))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
