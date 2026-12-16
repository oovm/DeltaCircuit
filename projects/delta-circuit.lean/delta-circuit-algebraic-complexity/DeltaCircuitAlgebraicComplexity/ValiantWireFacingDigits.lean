import DeltaCircuitAlgebraicComplexity.ValiantWireDigitPacking
import DeltaCircuitAlgebraicComplexity.ValiantWireFacingMinor

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E : Type} [Field K] [Fintype E] {w : ℕ}

open Digits

variable {n : E → ℕ} {q : ℕ}

/-- Restrict both ends to a common code. Every cut matrix becomes a
submatrix, including for subtotals after arbitrary cancellations. -/
theorem digit_rank (enc : ∀ e, (Fin (n e) → Fin q) ↪ Fin w)
    (c : Ends E Bool) (F : Table E K w) :
    cutRank (expand n c) (F ∘ Digits.pack n enc) ≤ cutRank c F := by
  let : DecidableEq (Slots n) := fun x y => Classical.propDecidable (x = y)
  let A := Matrix.of fun x y => F (splice c x y)
  have eq : Matrix.of (fun x y => (F ∘ Digits.pack n enc) (splice (expand n c) x y)) =
      A.submatrix (Digits.pack n enc) (Digits.pack n enc) := by
    ext x y
    simp only [A,of_apply,submatrix_apply,Function.comp_apply,local_pack]
  unfold cutRank
  rw [eq]
  exact Matrix.rank_submatrix_le _ _ _

/-- Full blocks give equality for every actual rank, with the same
coordinate permutation used on both axes for every original cut. -/
theorem digit_rank_eq (enc : ∀ e, (Fin (n e) → Fin q) ≃ Fin w)
    (c : Ends E Bool) (F : Table E K w) :
    cutRank (expand n c) (F ∘ Digits.pack n (fun e => (enc e).toEmbedding)) =
      cutRank c F := by
  let : DecidableEq (Slots n) := fun x y => Classical.propDecidable (x = y)
  let code := fun e => (enc e).toEmbedding
  let decode : Input E w → Input (Slots n) q := fun z =>
    (fun p => (enc p.1).symm (z.1 p.1) p.2,fun p => (enc p.1).symm (z.2 p.1) p.2)
  have cancel (z : Input E w) : Digits.pack n code (decode z) = z := by
    apply Prod.ext <;> funext e <;> simp only [Digits.pack,code,decode,Equiv.toEmbedding_apply]
    · exact (enc e).apply_symm_apply (z.1 e)
    · exact (enc e).apply_symm_apply (z.2 e)
  refine le_antisymm (digit_rank code c F) ?_
  let B := Matrix.of fun x y => F (Digits.pack n code (splice (expand n c) x y))
  have eq : Matrix.of (fun x y => F (splice c x y)) = B.submatrix decode decode := by
    ext x y
    simp only [B,of_apply,submatrix_apply,local_pack,cancel]
  unfold cutRank
  rw [eq]
  exact Matrix.rank_submatrix_le _ _ _

/-- One binary mask bounds all original cut ranks, counting every
chosen bit of a crossed letter instead of counting that letter once. -/
theorem digit_mask {F : Table E K w} {r : ℕ}
    (enc : ∀ e, (Fin (n e) → Fin q) ↪ Fin w)
    (pass : Passes r (F ∘ Digits.pack n enc))
    (wrong : F ∘ Digits.pack n enc ≠ agree K) :
    ∃ J : Finset (Slots n), r < J.card ∧ ∀ c : Ends E Bool,
      2 ^ (J.filter fun p => c.1 p.1 ≠ c.2 p.1).card ≤ cutRank c (F - agree K) := by
  obtain ⟨J,large,low⟩ := common_mask pass wrong
  have eq : (F ∘ Digits.pack n enc) - agree K = (F - agree K) ∘ Digits.pack n enc := by
    funext z
    simp only [Function.comp_apply,Pi.sub_apply,Digits.exact]
  rw [eq] at low
  exact ⟨J,large,fun c => (low (expand n c)).trans (digit_rank enc c _)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
