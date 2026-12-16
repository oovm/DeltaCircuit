import DeltaCircuitAlgebraicComplexity.ValiantWireFacingAffordable

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E : Type} [Field K] [Fintype E] {w : ℕ}

/-- A full intermediate rank makes the two outside matrices cancellable
even when they are rectangular. -/
theorem cancel_middle {X T : Type} [Fintype X] [Fintype T]
    (L : Matrix X T K) (R : Matrix T X K)
    (full : Fintype.card T ≤ (L * R).rank) :
    Function.Injective (fun M : Matrix T T K => L * (M * R)) := by
  have left := Matrix.vecMul_surjective_iff_rank_eq_card.mpr
    (le_antisymm (Matrix.rank_le_card_width L) (full.trans (Matrix.rank_mul_le_left _ _)))
  have right := Matrix.mulVec_surjective_iff_rank_eq_card.mpr
    (le_antisymm (Matrix.rank_le_card_height R) (full.trans (Matrix.rank_mul_le_right _ _)))
  choose U hu using fun i => left (fun j => (1 : Matrix T T K) i j)
  choose V hv using fun j => right (fun i => (1 : Matrix T T K) i j)
  let A : Matrix T X K := Matrix.of U
  let B : Matrix X T K := Matrix.of fun i j => V j i
  have al : A * L = 1 := by
    ext i j
    exact congrFun (hu i) j
  have rb : R * B = 1 := by
    ext i j
    exact congrFun (hv j) i
  have recover (M : Matrix T T K) : A * (L * (M * R)) * B = M := by
    rw [← Matrix.mul_assoc A,al,Matrix.one_mul,Matrix.mul_assoc,rb,Matrix.mul_one]
  intro M N eq
  change L * (M * R) = L * (N * R) at eq
  exact (recover M).symm.trans ((congrArg (fun P => A * P * B) eq).trans (recover N))

variable {I : Type} [Fintype I] {m : ℕ} {o : Input E w}
  {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {c : Ends E Bool}

theorem block_injective (h : Least m o a u v) (wide : m ≤ crossings c)
    (same : ∀ i ∈ S, a i = c) : Function.Injective (block S c o u v) := by
  let L : Matrix (Input E w) (↥S) K := Matrix.of fun x i => u i (splice c x o)
  let R : Matrix (↥S) (Input E w) K := Matrix.of fun j y => v j (splice c o y)
  have mat (M : Matrix (↥S) (↥S) K) :
      Matrix.of (fun x y => block S c o u v M (splice c x y)) = L * (M * R) := by
    ext x y
    change (∑ i : ↥S, ∑ j : ↥S, M i j • piece c o (u i) (v j)) (splice c x y) = _
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,piece,splice_left,splice_right,
      Matrix.mul_apply,of_apply,L,R,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
  have full := h.residual S _ (h.gap_mem S c same (fun _ => false)) c wide
  rw [sub_sub_cancel,cutRank,mat,Matrix.one_mul,← Fintype.card_coe] at full
  intro M N eq
  apply cancel_middle L R full
  change L * (M * R) = L * (N * R)
  rw [← mat,← mat,eq]

/-- A common list of tests separates all coefficient matrices of this
group. Only log₂ of the group size many crossed positions are needed. -/
theorem block_scores (h : Least m o a u v) (wide : m ≤ crossings c)
    (same : ∀ i ∈ S, a i = c) (M N : Matrix (↥S) (↥S) K) :
    (∀ z J, J ⊆ mismatch z → (J.filter fun e => c.1 e ≠ c.2 e).card ≤ Nat.log 2 S.card →
      score (block S c o u v M) z J = score (block S c o u v N) z J) ↔ M = N := by
  have small : cutRank c (block S c o u v M - block S c o u v N) < 2^(Nat.log 2 S.card+1) := by
    rw [← map_sub]
    refine (block_rank _ _ _ _ _ _).trans_lt ((Matrix.rank_le_card_width _).trans_lt ?_)
    rw [Fintype.card_coe]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  exact (single_cut_iff c small).trans (block_injective h wide same).eq_iff

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
