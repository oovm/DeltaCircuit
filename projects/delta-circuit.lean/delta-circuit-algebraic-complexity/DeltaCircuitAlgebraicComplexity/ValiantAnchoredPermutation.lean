import DeltaCircuitAlgebraicComplexity.ValiantRotationRank

/-!
An all-ones row and every other row missing a distinct entry give a
nonsingular matrix in any characteristic. Derange the constant words
separately so that every diagonal entry is one.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Rotation
open Finset Matrix

variable {n : ℕ}

/-- No division by the number of words is needed. -/
theorem anchored_rank {X K : Type} [Fintype X] [DecidableEq X] [Field K]
    (M : Matrix X X K) (a : X) (p : X → X) (inj : Function.Injective p)
    (entry : ∀ x y, M x y = 1 - if x ≠ a ∧ p x = y then 1 else 0) :
    M.rank = Fintype.card X := by
  let N := M.submatrix id p
  have row (v : X → K) (x : X) :
      N.mulVec v x = (∑ y, v y) - if x = a then 0 else v x := by
    simp only [N,mulVec,dotProduct,submatrix_apply,id_eq,entry,inj.eq_iff,sub_mul,
      one_mul,sum_sub_distrib]
    by_cases h : x = a
    · simp [h]
    · simp [h,ite_mul]
  have unit : IsUnit N := by
    apply mulVec_injective_iff_isUnit.mp
    intro v w h
    have same := congrFun h a
    rw [row,row,ite_eq_left rfl,ite_eq_left rfl,sub_zero,sub_zero] at same
    have rest : ∀ i, i ≠ a → v i = w i := by
      intro i ne
      have e := congrFun h i
      rw [row,row,same,ite_eq_right ne,ite_eq_right ne] at e
      exact neg_injective (add_left_cancel (by simpa only [sub_eq_add_neg] using e : (∑ j, w j) + -v i = (∑ j, w j) + -w i))
    funext i
    by_cases hi : i = a
    · subst i
      have part : ∑ j ∈ univ.erase a, v j = ∑ j ∈ univ.erase a, w j :=
        sum_congr rfl fun j hj => rest j (mem_erase.mp hj).1
      rw [← sum_erase_add _ _ (mem_univ a),← sum_erase_add univ w (mem_univ a),part] at same
      exact add_left_cancel same
    · exact rest _ hi
  exact le_antisymm (rank_le_card_width _)
    ((rank_of_isUnit N unit) ▸ (show N.rank ≤ M.rank from rank_submatrix_le M id p))

def flat (a : Fin (n+1)) : Index n := fun _ => a

theorem fixed (x : Index n) : shift x = x ↔ ∃ a, x = flat a := by
  rw [← List.ofFn_injective.eq_iff,ofFn_shift,List.rotate_one_eq_self_iff_eq_replicate]
  simp only [List.length_ofFn]
  exact exists_congr fun a => by rw [← List.ofFn_const, List.ofFn_injective.eq_iff]; rfl

theorem shift_inj : Function.Injective (shift (n := n)) := by
  intro x y eq
  apply List.ofFn_injective
  apply List.rotate_injective 1
  exact (ofFn_shift x).symm.trans ((congrArg List.ofFn eq).trans (ofFn_shift y))

theorem shift_flat (a : Fin (n+1)) : shift (flat a) = flat a := (fixed _).mpr ⟨_,rfl⟩

theorem moved {x : Index n} (h : shift x ≠ x) (a : Fin (n+1)) : shift x ≠ flat a := by
  intro eq
  have he := shift_inj (eq.trans (shift_flat a).symm)
  exact h (eq.trans he.symm)

def perm (x : Index n) : Index n :=
  if shift x = x then flat (x 0 + 1) else shift x

theorem perm_inj : Function.Injective (perm (n := n)) := by
  intro x y eq
  unfold perm at eq
  split at eq <;> rename_i hx <;> split at eq <;> rename_i hy
  · obtain ⟨a,rfl⟩ := (fixed _).mp hx
    obtain ⟨b,rfl⟩ := (fixed _).mp hy
    have h : a + 1 = b + 1 := congrFun eq 0
    rw [add_right_cancel h]
  · exact (moved hy _ eq.symm).elim
  · exact (moved hx _ eq).elim
  · exact shift_inj eq

theorem no_fixed (x : Index n) (h : x ≠ flat 0) : perm x ≠ x := by
  unfold perm
  split
  · rename_i e
    obtain ⟨a,rfl⟩ := (fixed _).mp e
    intro eq
    have h₁ : a + 1 = a := congrFun eq 0
    have val := congrArg Fin.val h₁
    rw [Fin.val_add_one] at val
    split at val
    · exact h (congrArg flat (Fin.ext val.symm))
    · omega
  · assumption

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Rotation
