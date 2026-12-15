import DeltaCircuitAlgebraicComplexity.ValiantReadBlendCost

/-! A polynomial bound for ordinary formulas, with no sharing between terms. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
open MvPolynomial Finset ProbeSpace
open scoped Classical

variable {I Q : Type} [DecidableEq Q] [Fintype Q]

theorem blend_size (K : Type) [Field K] (l : List I) (k : ℕ) (v w a b : Q) :
    Leaves (blend K l k v w a b) (blendCost (Fintype.card Q) l.length k) := by
  let _ : Nonempty Q := ⟨a⟩
  have short (r : List I) (y : Q) (t : ℕ) (h : r.length ≤ 1) :
      Leaves (entry K r a y) (blendCost (Fintype.card Q) r.length t) := by
    obtain ⟨_,tr,le⟩ := balanced K r a y 0 h
    rw [pow_zero] at le
    exact ⟨_,tr,le.trans (Nat.one_le_pow _ _ (by positivity))⟩
  induction l using List.twoStepInduction generalizing k b with
  | nil => rw [blend]; exact short _ _ _ (by simp)
  | singleton i => rw [blend]; exact short _ _ _ (by simp)
  | cons_cons i j l ih _ =>
    cases k with
    | zero => rw [blend]; exact fallback_size ..
    | succ k =>
      have ref : Tree (mark K i j v w) 1 :=
        (Tree.leaf (.inr ⟨_,rfl⟩)).mul (Tree.leaf (.inr ⟨_,rfl⟩))
      have terms (x : Q) (_ : x ∈ (univ : Finset Q)) :
          Leaves (blend K l k v w a x * (entry K [i,j] x b -
            if x = b then mark K i j v w else 0))
              (blendCost (Fintype.card Q) l.length k + (2*Fintype.card Q+2)) := by
        obtain ⟨_,tail,ht⟩ := ih k x
        obtain ⟨_,head,hh⟩ := balanced K [i,j] x b 1 (by simp)
        rw [pow_one] at hh
        split
        · exact ⟨_,tail.mul (head.sub ref),by omega⟩
        · exact ⟨_,tail.mul (head.sub (.leaf (.inl ⟨0,by simp⟩))),by omega⟩
      obtain ⟨_,r,hr⟩ := Leaves.sum univ univ_nonempty _ terms
      rw [card_univ] at hr
      obtain ⟨_,t,ht⟩ := ih (k+1) b
      rw [blend,List.length_cons,List.length_cons]
      exact ⟨_,(ref.mul t).add r,le_trans (by omega) (blend_step (Fintype.card Q) l.length k)⟩

theorem blend_poly (n k : ℕ) :
    blendCost (n+1) (n+2) k ≤ 48^(k+1)*(n+1)^(3*(k+1)) := by
  unfold blendCost
  rw [pow_mul,← mul_pow]
  apply Nat.pow_le_pow_left
  calc
    _ ≤ 4*(2*(n+1))^2*(3*(n+1)) := by gcongr <;> omega
    _ = _ := by ring

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
