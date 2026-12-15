import DeltaCircuitAlgebraicComplexity.ValiantWireBlockRows

/-! Rank of the subtotal after all cancellations, not a sum of ranks.
The measurement cut need not satisfy the width requirement. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

theorem Least.block_rank_lower (h : Least m o a u v) (S : Finset I) (ne : S.Nonempty)
    (J : Set E) (side : I → Bool) (locality : ∀ i ∉ S, readsBlock J (a i) (side i))
    (c : Ends E Bool) (pick : picks J c) :
    w ^ Fintype.card J ≤ cutRank c (portion S o a u v) := by
  obtain ⟨φ,read⟩ := h.row_tests S ne J side locality
  let F := portion S o a u v
  obtain ⟨T,ft,L,R,size,eq⟩ := factor_rank (fun x y => F (splice c x y))
  let A : Matrix (J → Fin w) T K := Matrix.of fun x i => L i (label J o x)
  let B : Matrix T (J → Fin w) K := Matrix.of fun i y =>
    φ (reinsert J (label J o y) (R i))
  have unit : A * B = 1 := by
    ext x y
    have row : (fun z => F (splice c (label J o x) z)) =
        ∑ i, L i (label J o x) • R i := by
      funext z
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using eq (label J o x) z
    have t := read c pick x y
    change φ (reinsert J (label J o y) (fun z => F (splice c (label J o x) z))) = _ at t
    rw [row,map_sum,map_sum] at t
    simpa only [A,B,Matrix.mul_apply,Matrix.of_apply,Matrix.one_apply,map_smul,smul_eq_mul] using t
  have bound := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
  rw [unit,Matrix.rank_one,Fintype.card_fun,Fintype.card_fin] at bound
  exact bound.trans_eq size

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
