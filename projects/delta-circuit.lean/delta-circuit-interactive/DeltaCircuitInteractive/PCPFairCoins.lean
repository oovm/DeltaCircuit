import DeltaCircuitInteractive.PCPIncidence
import Mathlib.Data.Nat.Log

namespace DeltaCircuit.Interactive.PCP.Coins

open BLR Hadamard.Alphabet Finset

variable {X A R : Type} {q m : ℕ}

def bits (m : ℕ) := Nat.clog 2 m

theorem enough (m : ℕ) : m ≤ 2^bits m := Nat.le_pow_clog (by decide) _

theorem tight (hm : 0 < m) : 2^bits m < 2*m := by
  cases h : bits m with
  | zero => simp; omega
  | succ k =>
    have lt : 2^k < m := Nat.pow_lt_of_lt_clog (show k < bits m by omega)
    rw [pow_succ]
    omega

abbrev Spare (m : ℕ) := Fin (2^bits m - m)

def draw (e : R ≃ Fin m) : Cube (bits m) ≃ (R ⊕ Spare m) :=
  (View.code (bits m)).trans ((finCongr (Nat.add_sub_of_le (enough m)).symm).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr e.symm (Equiv.refl _))))

variable (P : Strategy X A R q) (e : R ≃ Fin m)

def sample : Strategy X A (Cube (bits m)) q where
  plan x s := Sum.elim (P.plan x) (fun _ => .start) (draw e s)
  read x s := Sum.elim (P.read x) (fun _ _ => true) (draw e s)
  bound x s := by
    cases draw e s with
    | inl r => exact P.bound x r
    | inr _ => exact Nat.zero_le _

theorem real (x : X) (r : R) (w : A → Bool) :
    (sample P e).verifier.accept x ((draw e).symm (.inl r)) w = P.verifier.accept x r w := by
  simp only [Strategy.verifier, sample, Equiv.apply_symm_apply, Sum.elim_inl]

theorem spare (x : X) (i : Spare m) (w : A → Bool) :
    (sample P e).verifier.accept x ((draw e).symm (.inr i)) w = true ∧
      ((sample P e).plan x ((draw e).symm (.inr i))).cost = 0 := by
  simp [Strategy.verifier, sample, Schedule.cost]

theorem rejected [Fintype R] (x : X) (w : A → Bool) :
    (sample P e).verifier.rejected x w = P.verifier.rejected x w := by
  rw [Verifier.rejected, ← Equiv.sum_comp (draw e).symm, Fintype.sum_sum_type]
  simp only [real, (spare P e x _ w).1, ite_true, sum_const_zero, add_zero]
  rfl

end DeltaCircuit.Interactive.PCP.Coins
