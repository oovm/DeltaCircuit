import DeltaCircuitAlgebraicComplexity.ValiantWireMenuCapacity
import Mathlib.Data.Nat.Log

/-! Detect a row with insufficient capacity in every covering menu.
The load counts menu entries, never copies of a summand. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {w q : ℕ}
  {a : I → Ends E Bool} {o : Ends E (Fin w)}

variable {R : Type} [Fintype R] {L p : ℕ}

namespace Digits

def share (w : ℕ) (c : R → Ends E Bool) (e : E) :=
  Nat.log 2 w / loadAt c e

def light (L : ℕ) (c : R → Ends E Bool) (e : E) : ℕ :=
  if loadAt c e ≤ L then 1 else 0

omit [Fintype E] in
theorem share_fits (c : R → Ends E Bool) (hw : 0 < w) (e : E) :
    2 ^ (share w c e * loadAt c e) ≤ w :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self _ _)).trans
    (Nat.pow_log_le_self 2 hw.ne')

/-- One extra light wire absorbs the rounding for a sufficiently large alphabet. -/
theorem alphabet_gap (hL : 0 < L) (large : (2^L)^(L*p) ≤ w) :
    ∃ q : ℕ, 0 < q ∧ q^L ≤ w ∧ w^p ≤ q^(L*p+1) := by
  have two : 1 < 2^L := one_lt_pow₀ (by decide) hL.ne'
  let t := Nat.log (2^L) w
  have top : w < (2^L)^(t+1) := Nat.lt_pow_succ_log_self two w
  have le : L*p ≤ t := Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right two).mp
    (large.trans_lt top))
  have hw : 0 < w := lt_of_lt_of_le (by positivity) large
  refine ⟨2^t,by positivity,?_,(Nat.pow_le_pow_left top.le _).trans ?_⟩
  · rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_log_le_self _ hw.ne'
  · simp only [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith only [le]

end Digits
open Digits

theorem Realizes.share_deficit (h : Realizes K a o) (hw : 0 < w)
    (c : R → Ends E Bool) (cover : Covers c (share w c) a) :
    ∃ j, 2 ^ budgetAt (share w c) (c j) ≤ Fintype.card I := by
  by_contra! high
  have big := h.menu_capacity c (share w c) cover (by decide : 0 < 2) (share_fits c hw)
    (p := Nat.log 2 (Fintype.card I) + 1) (fun j => by
      by_contra! low
      have nz : 0 < Fintype.card I := by
        have one := h.menu_capacity c (share w c) cover (by decide : 0 < 2)
          (share_fits c hw) (p := 0) (fun _ => Nat.zero_le _)
        rw [pow_zero] at one
        omega
      exact (high j).not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.le_of_lt_succ low)).trans (Nat.pow_log_le_self 2 nz.ne')))
  exact (Nat.lt_pow_succ_log_self Nat.one_lt_two _).not_ge big

theorem Realizes.few_light (h : Realizes K a o) (c : R → Ends E Bool)
    (cover : Covers c (light L c) a) (hL : 0 < L) (large : (2^L)^(L*p) ≤ w)
    (cheap : Fintype.card I < w^p) :
    ∃ j, budgetAt (light L c) (c j) ≤ L*p := by
  obtain ⟨q,positive,fit,gap⟩ := alphabet_gap hL large
  by_contra! wide
  refine cheap.not_ge (gap.trans (h.menu_capacity c (light L c) cover positive
    (fun e => ?_) (fun j => wide j)))
  apply le_trans _ fit
  apply Nat.pow_le_pow_right positive
  unfold light
  split
  · rwa [one_mul]
  · rw [zero_mul]; exact Nat.zero_le _

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
