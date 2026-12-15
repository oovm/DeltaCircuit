import DeltaCircuitAlgebraicComplexity.ValiantWirePreferred
import DeltaCircuitAlgebraicComplexity.ValiantWirePencil

/-! The residual must pay for actual ranks after all cancellations,
including a simultaneous change of several cuts at no size saving. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w b : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

theorem Preferred.rerank (h : Preferred cost m o a u v) (S : Finset I)
    (side : I → Bool) {G : Table E K w} (mem : G ∈ outside S o a u v side)
    {J : Type} [Fintype J] (d : J → Ends E Bool) (F : J → Table E K w)
    (wide : ∀ j, m ≤ crossings (d j)) (eq : agree K - G = ∑ j, F j)
    (size : (∑ j, cutRank (d j) (F j)) ≤ S.card) :
    (∑ i ∈ S, cost (a i)) ≤ ∑ j, cutRank (d j) (F j) * cost (d j) := by
  choose T ft U V count fac using fun j => factor_cut (d j) (F j) o
  let _ : ∀ j, Fintype (T j) := ft
  have bound := h.exchange S side mem (fun j : Σ l, T l => d j.1)
    (fun j => U j.1 j.2) (fun j => V j.1 j.2) (fun j => wide j.1) (by
      intro z
      have step := congrFun eq z
      rw [Pi.sub_apply,Finset.sum_apply] at step
      rw [step,Fintype.sum_sigma]
      exact sum_congr rfl fun j _ => fac j z) (by
      rwa [Fintype.card_sigma,show (fun j => Fintype.card (T j)) =
        (fun j => cutRank (d j) (F j)) from funext count])
  simpa only [Fintype.sum_sigma,sum_const,card_univ,smul_eq_mul,count] using bound

theorem Preferred.strict_residual (h : Preferred cost m o a u v) (S : Finset I)
    (side : I → Bool) {G : Table E K w} (mem : G ∈ outside S o a u v side)
    (d : Ends E Bool) (wide : m ≤ crossings d)
    (less : S.card * cost d < ∑ i ∈ S, cost (a i)) :
    S.card < cutRank d (agree K - G) := by
  by_contra! low
  have le := h.rerank S side mem (fun _ : Unit => d) (fun _ => agree K - G)
    (fun _ => wide) (by simp) (by simpa using low)
  simp only [Fintype.sum_unique] at le
  exact less.not_ge (le.trans (Nat.mul_le_mul_right _ low))

open Matrix

theorem Preferred.swap_gap (h : Preferred cost m o a u v) (S : Finset I)
    (c d : Ends E Bool) (wc : m ≤ crossings c) (wd : m ≤ crossings d)
    (same : ∀ i ∈ S, a i = c) (less : cost d < cost c) (side : I → Bool)
    (M : Matrix (↥S) (↥S) K) {G : Table E K w} (mem : G ∈ outside S o a u v side)
    (drop : (1 - M).rank < S.card) :
    S.card < (1 - M).rank + cutRank d (block S c o u v M - G) := by
  by_contra! small
  let A := block S c o u v (1 - M)
  let B := block S c o u v M - G
  let H := agree K - block S c o u v 1 + G
  have inH : H ∈ outside S o a u v side :=
    Submodule.add_mem _ (h.toLeast.gap_mem S c same side) mem
  have bd : cutRank c A ≤ (1 - M).rank := block_rank _ _ _ _ _ _
  have lt := bd.trans_lt drop
  have two : cutRank c A + cutRank d B ≤ S.card :=
    (Nat.add_le_add_right bd _).trans small
  have comp := h.rerank S side inH (fun b : Bool => if b then c else d)
    (fun b => if b then A else B) (by rintro (_|_); exact wd; exact wc)
    (by simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,A,B,H,map_sub]; abel)
    (by simpa using two)
  have val : (∑ i ∈ S, cost (a i)) = S.card * cost c := by
    simp only [sum_congr rfl (fun i hi => congrArg cost (same i hi)),sum_const,smul_eq_mul]
  rw [val] at comp
  simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false] at comp
  have slack := Nat.mul_lt_mul_of_pos_left less (show 0 < S.card - cutRank c A by omega)
  have cmp := Nat.mul_le_mul_right (cost d) (show cutRank d B ≤ S.card - cutRank c A by omega)
  rw [Nat.sub_mul,Nat.sub_mul] at slack
  rw [Nat.sub_mul] at cmp
  have le := Nat.mul_le_mul_right (cost d) lt.le
  have le' := Nat.mul_le_mul_right (cost c) lt.le
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
