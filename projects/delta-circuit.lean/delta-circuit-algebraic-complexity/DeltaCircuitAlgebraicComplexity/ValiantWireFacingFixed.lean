import DeltaCircuitAlgebraicComplexity.ValiantWireFacingSilence

/-! A common large space for all orientations, with exact action by
each band. Its codimension is strictly below one alphabet slice. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}

open Module

variable {W : Submodule K (Word E w → K)} {p : ℕ}

theorem Silent.fixed (quiet : Silent W o a u v p)
    (total : ∀ z, agree K z = ∑ i, piece (a i) o (u i) (v i) z)
    (s : E → Bool) {x : Word E w → K} (hx : x ∈ W) :
    read s (portion (band a s p) o a u v) *ᵥ x = x := by
  let B := band a s p
  let F := raw s o a u v
  have full : ∑ i, F i = 1 := by
    rw [← read_agree (K := K) (w := w) s]
    ext y z
    simp only [F,raw,read,Matrix.sum_apply,Matrix.of_apply,total]
  have part : read s (portion B o a u v) = ∑ i ∈ B, F i := by
    ext y z
    simp only [F,raw,read,Matrix.sum_apply,Matrix.of_apply,portion,Finset.sum_apply]
  have skip : (∑ i ∈ univ \ B, F i) *ᵥ x = 0 := by
    rw [Matrix.sum_mulVec]
    apply sum_eq_zero
    intro i hi
    exact quiet s i (by simpa [B,band] using hi) x hx
  have all := congrArg (fun A : Square E K w => A *ᵥ x) full
  change (∑ i, F i) *ᵥ x = (1 : Square E K w) *ᵥ x at all
  rw [← sum_sdiff (subset_univ B)] at all
  rw [Matrix.add_mulVec,skip,zero_add,Matrix.one_mulVec] at all
  rw [part]
  exact all

theorem broad_space (total : ∀ z, agree K z = ∑ i, piece (a i) o (u i) (v i) z)
    (room : p+2 ≤ Fintype.card E) (large : 2 ^ Fintype.card E < w)
    (small : Fintype.card I < w^p) :
    ∃ W : Submodule K (Word E w → K), Silent W o a u v (p+2) ∧
      (w-1) * w^(Fintype.card E-1) < finrank K W ∧
      ∀ s, ∀ x ∈ W, read s (portion (band a s (p+2)) o a u v) *ᵥ x = x := by
  have pos : 0 < w := (Nat.zero_le _).trans_lt large
  obtain ⟨W,quiet,bound⟩ := common_silence pos (p+2) o a u v
  refine ⟨W,quiet,?_,fun s _ hx => quiet.fixed total s hx⟩
  have scale : 2 ^ Fintype.card E * Fintype.card I < w^(p+1) := by
    rw [pow_succ']
    exact (Nat.mul_le_mul_right _ large.le).trans_lt (Nat.mul_lt_mul_of_pos_left small pos)
  have loss := Nat.mul_lt_mul_of_pos_right scale (pow_pos pos (Fintype.card E - (p+2)))
  rw [← pow_add,show p+1+(Fintype.card E-(p+2)) = Fintype.card E-1 by omega] at loss
  have eq : w ^ Fintype.card E = (w-1) * w^(Fintype.card E-1) + w^(Fintype.card E-1) := by
    rw [← Nat.succ_mul,show (w-1).succ = w by omega,← pow_succ',
      show Fintype.card E-1+1 = Fintype.card E by omega]
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
