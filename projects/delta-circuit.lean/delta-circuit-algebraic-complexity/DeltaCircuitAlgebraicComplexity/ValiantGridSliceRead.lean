import DeltaCircuitAlgebraicComplexity.ValiantGridSliceCombination

/-! Read four independently variable endpoints. A deficient first endpoint
can be cancelled while each other term uses its own cut of the second wire. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Matrix
variable {d : ℕ} {Q K A : Type} [Field K] [Fintype Q] {i j : Fin d}
  {y z : Format (Arena d) K} {f : Tensor (Arena d) y.alphabet K}

def EndRead (i j : Fin d) (w : Q → Q → Q → Q → Arena d → A) : Prop :=
  ∀ a b x y a' b' x' y' s,
    (s = tipAt i true → a = a') → (s = tipAt i false → b = b') →
    (s = tipAt j true → x = x') → (s = tipAt j false → y = y') →
    w a b x y s = w a' b' x' y' s

def reducedRead (w : Q → Q → Q → Q → Arena d → A) (v : Q → K) (b : Q)
    (g : Tensor (Arena d) A K) : Matrix Q Q K :=
  Matrix.of fun x y => ∑ a, v a * g (w a b x y)

theorem read_rank {L R : Type} [Fintype R] [Nonempty L] [Nonempty R] (m : Locally z (rebox y f))
    (h : Arena d → ℝ) (t : ℝ) (w : L → R → Arena d → y.alphabet)
    (l : ∀ x r r' s, h s < t → w x r s = w x r' s)
    (r : ∀ a a' b s, ¬h s < t → w a b s = w a' b s) :
    (Matrix.of fun a b => f (w a b)).rank ≤ levelRank h t z := by
  classical
  let := y.finite
  let := z.finite
  let e := Equiv.sumCompl fun s => h s < t
  let U := fun x (s : {s // h s < t}) => w x (Classical.arbitrary R) s.val
  let V := fun x (s : {s // ¬h s < t}) => w (Classical.arbitrary L) x s.val
  have eq : (Matrix.of fun i j => f (w i j)) = (Cut.flat e f).submatrix U V := by
    ext i j
    apply congrArg f
    funext s
    obtain ⟨s | s,rfl⟩ := e.surjective s
    · rw [Cut.join,Equiv.symm_apply_apply]
      exact l _ _ _ s.val s.property
    · rw [Cut.join,Equiv.symm_apply_apply]
      exact r _ _ _ s.val s.property
  rw [eq]
  exact (rank_submatrix_le _ _ _).trans (Cut.monotone e (show Restricts z.data f from m))

theorem EndRead.cancel {w : Q → Q → Q → Q → Arena d → y.alphabet}
    (u : EndRead i j w) (ne : i ≠ j) (m : Locally z (rebox y f))
    (lt : levelRank (isolateTip i) 1 z < Fintype.card Q) :
    ∃ (v : Q → K) (b : Q), v b = 1 ∧ reducedRead w v b f = 0 := by
  have nz : Nonempty Q := Fintype.card_pos_iff.mp (Nat.zero_le _ |>.trans_lt lt)
  let p := fun a (r : Q × Q × Q) => w a r.1 r.2.1 r.2.2
  have le := read_rank m (isolateTip i) 1 p (by
    intro a r r' s hs
    have e : s = tipAt i true := by by_contra h; simp [isolateTip,h] at hs
    apply u <;> simp [e,tipAt,ne]) (by
    intro a a' b s hs
    have e : s ≠ tipAt i true := by intro h; simp [isolateTip,h] at hs
    apply u <;> simp [e])
  obtain ⟨v,b,vb,zero⟩ := slice_kernel _ (le.trans_lt lt)
  refine ⟨v,b,vb,?_⟩
  ext x y
  exact zero (b,x,y)

theorem EndRead.rank {w : Q → Q → Q → Q → Arena d → y.alphabet}
    (u : EndRead i j w) (m : Locally z (rebox y f)) (v : Q → K) (b : Q)
    {h : Arena d → ℝ} {t : ℝ} (face : Faces h t j true) :
    (reducedRead w v b f).rank ≤ levelRank h t z := by
  let : Nonempty Q := ⟨b⟩
  have row : h (tipAt j true) < t := face.1
  have col : ¬h (tipAt j false) < t := face.2
  by_cases e : h (tipAt i true) < t
  · have rank := read_rank m h t (fun (r : Q × Q) y => w r.1 b r.2 y)
      (by intro r y y' s hs; apply u <;> grind)
      (by intro r r' y s hs; apply u <;> grind)
    exact (combine_rows (Matrix.of fun (r : Q × Q) y => f (w r.1 b r.2 y)) v).trans rank
  · have rank := read_rank m h t (fun x (r : Q × Q) => w r.1 b x r.2)
      (by intro x r r' s hs; apply u <;> grind)
      (by intro x x' r s hs; apply u <;> grind)
    exact (combine_cols (Matrix.of fun x (r : Q × Q) => f (w r.1 b x r.2)) v).trans rank

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
