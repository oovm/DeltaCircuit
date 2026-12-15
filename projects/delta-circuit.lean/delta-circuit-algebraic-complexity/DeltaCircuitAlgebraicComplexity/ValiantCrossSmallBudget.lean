import DeltaCircuitAlgebraicComplexity.ValiantCrossExact

/-! Exact rank tradeoff when the first rank times the address count fits in the second address set. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q P : Type} [Field K] [Fintype I] [DecidableEq I]
  [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P]

/-- Extend a matrix by zero on new addresses without expanding its intermediate space. -/
def pad (P : Type) (F : EndMat (I × Q) K) : EndMat (I × (Q ⊕ P)) K :=
  Matrix.of fun i j => Sum.elim (fun x => Sum.elim (fun y => F (i.1,x) (j.1,y))
    (fun _ => 0) j.2) (fun _ => 0) i.2

theorem pad_rank (P : Type) [Fintype P] (F : EndMat (I × Q) K) :
    (pad P F).rank ≤ F.rank := by
  obtain ⟨A,B,_,_,e,_,_⟩ := split_rank F
  let U : Matrix (I × (Q ⊕ P)) (Fin F.rank) K :=
    Matrix.of fun i t => Sum.elim (fun x => A (i.1,x) t) (fun _ => 0) i.2
  let V : Matrix (Fin F.rank) (I × (Q ⊕ P)) K :=
    Matrix.of fun t j => Sum.elim (fun y => B t (j.1,y)) (fun _ => 0) j.2
  have eq : pad P F = U * V := by
    apply Matrix.ext
    rintro ⟨i,x|x⟩ ⟨j,y|y⟩
    · exact (congrFun (congrFun e (i,x)) (j,y)).symm
    all_goals simp [pad,Matrix.mul_apply,U,V]
  exact (congrArg Matrix.rank eq).le.trans
    ((rank_mul_le_left U V).trans ((rank_le_card_width U).trans (Fintype.card_fin _).le))

def tailId (K I Q P : Type) [Field K] [DecidableEq I] [DecidableEq P] :
    EndMat (I × (Q ⊕ P)) K :=
  (pad Q (1 : EndMat (I × P) K)).submatrix
    (fun p => (p.1,p.2.swap)) (fun p => (p.1,p.2.swap))

theorem tail_rank (K I Q P : Type) [Field K] [Fintype I] [DecidableEq I]
    [Fintype Q] [Fintype P] [DecidableEq P] :
    (tailId K I Q P).rank ≤ Fintype.card I * Fintype.card P := by
  unfold tailId
  refine (rank_submatrix_le _ _ _).trans ((pad_rank _ _).trans ?_)
  rw [rank_one,Fintype.card_prod]

theorem Joint.extra {F G : EndMat (I × Q) K} (h : Joint F G)
    (P : Type) [DecidableEq P] :
    Joint (pad P F) (pad P G + tailId K I Q P) := by
  rintro i j (x|x) (y|y)
  · simpa [pad,tailId,Matrix.one_apply] using h i j x y
  · simp [pad,tailId,Matrix.one_apply]
  · simp [pad,tailId,Matrix.one_apply]
  · by_cases e : i = j
    · subst j
      simp [pad,tailId,Matrix.one_apply]
    · simp [pad,tailId,Matrix.one_apply,e,Ne.symm e]

theorem Joint.rename {F G : EndMat (I × Q) K} (h : Joint F G) (e : P ≃ Q) :
    Joint (F.submatrix (fun a : I × P => (a.1,e a.2)) (fun a => (a.1,e a.2)))
      (G.submatrix (fun a => (a.1,e a.2)) (fun a => (a.1,e a.2))) := by
  intro i j x y
  simpa [Matrix.one_apply] using h i j (e x) (e y)

theorem small_budget_iff (K I Q : Type) [Field K] [Fintype I] [LinearOrder I]
    [Fintype Q] [DecidableEq Q] (t l s : ℕ)
    (size : Fintype.card Q = Fintype.card I * t + l) :
    (∃ F G : EndMat (I × Q) K, Joint F G ∧ F.rank ≤ t ∧ G.rank ≤ s) ↔
      (Fintype.card I).choose 2 * t + Fintype.card I * l ≤ s := by
  let m := Fintype.card I
  constructor
  · rintro ⟨F,G,h,cf,cg⟩
    have low := (h.triangular (m := m) le_rfl).2
    have cap := Nat.mul_le_mul_left ((m+1).choose 2) cf
    have e (m : ℕ) : m.choose 2 + (m+1).choose 2 = m * m := by
      rw [Nat.choose_succ_succ m 1,Nat.choose_one_right]
      have a := Nat.choose_two_right m
      have b := Nat.even_mul_pred_self m
      have z := Nat.div_mul_cancel b.two_dvd
      rw [a]
      cases m with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel] at z ⊢
        nlinarith
    change Fintype.card Q = m*t+l at size
    change m.choose 2 * t + m*l ≤ s
    rw [size,Nat.mul_add,← Nat.mul_assoc,← e m,Nat.add_mul] at low
    omega
  · intro bound
    let e : Q ≃ ((I × Fin t) ⊕ Fin l) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_prod,
        Fintype.card_fin,Fintype.card_fin,size])
    have h := ((exterior_joint K I (Fin t)).extra (Fin l)).rename e
    refine ⟨_,_,h,?_,?_⟩
    · refine (rank_submatrix_le _ _ _).trans ((pad_rank _ _).trans ?_)
      simpa only [Fintype.card_fin] using parallel_bound K I (Fin t)
    · refine (rank_submatrix_le _ _ _).trans ((rank_plus _ _).trans ?_)
      have a := pad_rank (Fin l) (exterior K I (Fin t))
      rw [exterior_exact,Fintype.card_fin] at a
      have b := tail_rank K I (I × Fin t) (Fin l)
      rw [Fintype.card_fin] at b
      exact (Nat.add_le_add a b).trans bound

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
