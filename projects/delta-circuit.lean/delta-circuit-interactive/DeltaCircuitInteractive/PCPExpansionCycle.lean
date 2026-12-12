import DeltaCircuitInteractive.PCPExpansionSearch
import DeltaCircuitInteractive.PCPWalkBoundary

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion

open Finset

variable {n d c : ℕ}

/-- If no edge leaves, balance also excludes entries. The rotator
then forces all positions to carry the same bit. -/
private theorem no_exit (S : Fin n → Bool)
    (zero : (∑ x, bit (S x && !S (finRotate n x))) = 0)
    (small : weight S ≤ weight (fun x => !S x)) : weight S = 0 := by
  have rev := (Walk.balance (finRotate n) S).trans zero
  have step (x : Fin n) : S x = S (finRotate n x) := by
    have f := Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp zero x (mem_univ _)
    have b := Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp rev
      (finRotate n x) (mem_univ _)
    rw [Equiv.symm_apply_apply] at b
    revert f b
    cases S x <;> cases S (finRotate n x) <;> decide
  cases n with
  | zero => simp [weight]
  | succ n =>
    have same (x : Fin (n+1)) : S x = S 0 := by
      induction x using Fin.induction with
      | zero => rfl
      | succ i ih =>
        have h := step i.castSucc
        rw [show finRotate (n+1) i.castSucc = i.succ from finRotate_of_lt i.isLt] at h
        exact h.symm.trans ih
    cases h : S 0 with
    | false => exact sum_eq_zero fun x _ => by rw [same x, h]; rfl
    | true =>
      apply Nat.eq_zero_of_le_zero
      exact small.trans_eq (sum_eq_zero fun x _ => by change bit (!S x) = 0; rw [same x, h]; rfl)

theorem rotation_cut (size : n ≤ 2*(c*d)+1) :
    CutBound (fun _ : Fin d => finRotate n) c := by
  intro S small
  have bound := small_support S small
  rw [Fintype.card_fin] at bound
  let k := ∑ x, bit (S x && !S (finRotate n x))
  rcases Nat.eq_zero_or_pos k with zero | pos
  · rw [no_exit S zero small]
    exact Nat.zero_le _
  · simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum, ← Nat.mul_assoc]
    exact (show weight S ≤ c*d by omega).trans (Nat.le_mul_of_pos_right _ pos)

def reference : Generator := fun n =>
  if n ≤ 257 then fun _ => finRotate n else search n

theorem reference_valid : Valid reference := by
  intro n
  unfold reference
  split
  · exact rotation_cut (by omega)
  · exact search_valid n

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion
