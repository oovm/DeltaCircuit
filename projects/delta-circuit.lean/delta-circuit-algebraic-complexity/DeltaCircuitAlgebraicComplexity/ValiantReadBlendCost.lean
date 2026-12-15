import DeltaCircuitAlgebraicComplexity.ValiantReadBlendDegree

/-! Count separate leaves for each recursive call, including all correction terms. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
open MvPolynomial Finset ProbeSpace
open scoped Classical

variable {I Q : Type} [DecidableEq Q] [Fintype Q]

def blendCost (w L k : ℕ) := (4*(w+1)^2*(L+1))^(k+1)

theorem fallback_size (K : Type) [Field K] (l : List I) (v w a b : Q) :
    Leaves (fallback K l v w a b) (blendCost (Fintype.card Q) l.length 0) := by
  let _ : Nonempty Q := ⟨a⟩
  have loop : Leaves (loops K l v w) (l.length+1) := by
    induction l generalizing v w with
    | nil => exact ⟨0,.leaf (.inl ⟨1,by simp [loops]⟩),by simp⟩
    | cons i l ih =>
      obtain ⟨_,tr,h⟩ := ih w v
      rw [loops,List.length_cons]
      exact ⟨_,(Tree.leaf (.inr ⟨_,rfl⟩)).mul tr,by omega⟩
  have edges : Leaves (allEdges K (Q := Q) l) (l.length*(Fintype.card Q)^2+1) := by
    clear loop
    unfold allEdges
    induction l with
    | nil => exact ⟨0,.leaf (.inl ⟨1,by simp [rectangle]⟩),by simp⟩
    | cons i l ih =>
      obtain ⟨_,tr,h⟩ := ih
      have edge (x : Q × Q) (_ : x ∈ (univ : Finset (Q × Q))) :
          Leaves (X (i,x) : MvPolynomial (Var I Q) K) 1 := ⟨0,.leaf (.inr ⟨_,rfl⟩),le_rfl⟩
      obtain ⟨_,t,g⟩ := Leaves.sum univ univ_nonempty _ edge
      rw [card_univ,Fintype.card_prod,mul_one,← pow_two] at g
      rw [rectangle,List.length_cons,Nat.succ_mul]
      exact ⟨_,t.mul tr,by omega⟩
  obtain ⟨_,u,hu⟩ := edges
  obtain ⟨_,t,ht⟩ := loop
  refine ⟨_,u.add ((Tree.leaf (.inl ⟨_,rfl⟩)).mul t),?_⟩
  unfold blendCost
  rw [pow_one]
  have room := Nat.mul_le_mul_right (l.length+1)
    (show (Fintype.card Q)^2+3 ≤ 4*(Fintype.card Q+1)^2 by
      nlinarith [Nat.zero_le (Fintype.card Q),Nat.zero_le ((Fintype.card Q)^2)])
  nlinarith

theorem blend_step (w L k : ℕ) :
    2 + blendCost w L (k+1) + w*(blendCost w L k + (2*w+2)) ≤
      blendCost w (L+2) (k+1) := by
  let M := 4*(w+1)^2
  have pos : 1 ≤ (M*(L+1))^(k+1) := Nat.one_le_pow _ _ (by unfold M; positivity)
  have le : 2 + w*(1+(2*w+2)) ≤ 2*M := by unfold M; nlinarith
  have inc := Nat.pow_le_pow_left (Nat.mul_le_mul_left M (show L+1 ≤ L+2+1 by omega)) (k+1)
  unfold blendCost
  rw [pow_succ _ (k+1),pow_succ _ (k+1)]
  calc
    _ ≤ (M*(L+1))^(k+1) * (M*(L+2+1)) := by
      have more := Nat.mul_le_mul_right ((M*(L+1))^(k+1)) le
      have extra := Nat.mul_le_mul_left (2+w*(2*w+2)) pos
      change 2 + (M*(L+1))^(k+1)*(M*(L+1)) + w*((M*(L+1))^(k+1)+(2*w+2)) ≤ _
      nlinarith
    _ ≤ _ := Nat.mul_le_mul_right _ inc

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
