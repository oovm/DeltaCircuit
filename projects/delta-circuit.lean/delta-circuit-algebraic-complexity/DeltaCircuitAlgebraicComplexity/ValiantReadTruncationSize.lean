import DeltaCircuitAlgebraicComplexity.ValiantReadTruncation

/-! Degree and cost of one ordinary formula for all sparse experiments.
There is no sharing between summands in the upper bound. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
open MvPolynomial Finset ProbeSpace
open scoped Classical

variable {K I Q : Type} [Field K] [DecidableEq Q] [Fintype Q]

theorem approx_degree (K : Type) [Field K] (l : List I) (k : ℕ) (a b : Q) :
    (approx K l k a b).totalDegree ≤ k := by
  induction l generalizing k b with
  | nil => rw [approx]; split <;> simp
  | cons i l ih =>
    cases k with
    | zero => rw [approx]; split <;> simp
    | succ k =>
      rw [approx]
      apply (totalDegree_add _ _).trans
      refine max_le (ih _ _) (totalDegree_finsetSum_le fun j _ => ?_)
      apply (totalDegree_mul _ _).trans
      exact Nat.add_le_add (ih k j) ((totalDegree_sub _ _).trans (by split <;> simp))

theorem cost_step (w L k : ℕ) :
    (1+3*w*L)^(k+1) + w*((1+3*w*L)^k+2) ≤ (1+3*w*(L+1))^(k+1) := by
  have one := Nat.one_le_pow k (1+3*w*L) (by omega)
  have inc := Nat.pow_le_pow_left (show 1+3*w*L ≤ 1+3*w*(L+1) by nlinarith) k
  rw [pow_succ,pow_succ _ k]
  calc
    _ ≤ (1+3*w*L)^k * (1+3*w*(L+1)) := by nlinarith [Nat.mul_le_mul_left w one]
    _ ≤ _ := Nat.mul_le_mul_right _ inc

theorem approx_size (K : Type) [Field K] (l : List I) (k : ℕ) (a b : Q) :
    Leaves (approx K l k a b) ((1+3*Fintype.card Q*l.length)^k) := by
  have leaf (a b : Q) : Tree (if a = b then 1 else (0 : MvPolynomial (Var I Q) K)) 0 := by
    split
    · exact .leaf (.inl ⟨1,by simp⟩)
    · exact .leaf (.inl ⟨0,by simp⟩)
  induction l generalizing k b with
  | nil => rw [approx]; exact ⟨_,leaf a b,by simp⟩
  | cons i l ih =>
    cases k with
    | zero => rw [approx]; exact ⟨_,leaf a b,by simp⟩
    | succ k =>
      have ni : Nonempty Q := ⟨a⟩
      rw [approx,List.length_cons]
      obtain ⟨j,g,left⟩ := ih (k+1) b
      have terms (x : Q) (_ : x ∈ (univ : Finset Q)) :
          Leaves (approx K l k a x * (X (i,x,b) - if x = b then 1 else 0))
            ((1+3*Fintype.card Q*l.length)^k+2) := by
        obtain ⟨s,h,le⟩ := ih k x
        exact ⟨_,h.mul ((Tree.leaf (.inr ⟨_,rfl⟩)).sub (leaf x b)),by omega⟩
      obtain ⟨u,f,right⟩ := Leaves.sum univ univ_nonempty _ terms
      rw [card_univ] at right
      exact ⟨_,g.add f,le_trans (by omega) (cost_step (Fintype.card Q) l.length k)⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
