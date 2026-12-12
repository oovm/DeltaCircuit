import DeltaCircuitAlgebraicComplexity.ValiantBlockCriterion

/-! Pin all internal sites before comparing the ranks on the two terminal
sides. The same observed matrix must fit into both flattenings. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Terminal Matrix

variable {d : ℕ} {K A B : Type} [Field K]

def wall (d : ℕ) (s : Bool) : Fin d ⊕ (Slot d ⊕ Fin d) ≃ Arena d where
  toFun
    | .inl i => .inr (i,s)
    | .inr (.inl t) => .inl t
    | .inr (.inr i) => .inr (i,!s)
  invFun
    | .inl t => .inr (.inl t)
    | .inr (i,b) => if b = s then .inl i else .inr (.inr i)
  left_inv := by
    rintro (i | (t | i)) <;> cases s <;> simp
  right_inv := by
    rintro (t | ⟨i,b⟩)
    · rfl
    · cases s <;> cases b <;> rfl

def ports (d : ℕ) : Fin d ⊕ Fin d ≃ Port d where
  toFun := Sum.elim (fun i => (i,false)) (fun i => (i,true))
  invFun := fun (i,b) => if b then .inr i else .inl i
  left_inv := by rintro (i | i) <;> rfl
  right_inv := by rintro ⟨i, b⟩; cases b <;> rfl

def observe (a : A) (f : Tensor (Arena d) A K) : Table d A K :=
  fun z => f (Sum.elim (fun _ => a) z)

theorem observe_tensor (a : A) (b : B) (f : Tensor (Arena d) A K) (g : Tensor (Arena d) B K) :
    observe (a,b) (tensor f g) = tensor (observe a f) (observe b g) := by
  funext z
  unfold observe tensor
  congr 2 <;> funext i <;> cases i <;> rfl

theorem rank_plus {M N : Type} [Fintype M] [Fintype N] (X Y : Matrix M N K) :
    (X+Y).rank ≤ X.rank + Y.rank := by
  obtain ⟨U,V,_,_,e,_,_⟩ := split_rank X
  obtain ⟨W,Z,_,_,f,_,_⟩ := split_rank Y
  let P : Matrix M (Fin X.rank ⊕ Fin Y.rank) K := Matrix.of fun i => Sum.elim (U i) (W i)
  let Q : Matrix (Fin X.rank ⊕ Fin Y.rank) N K := Matrix.of (Sum.elim V Z)
  have eq : X+Y = P * Q := by
    ext i j
    change X i j + Y i j = _
    rw [← congrFun (congrFun e i) j, ← congrFun (congrFun f i) j]
    simp [P,Q,Matrix.mul_apply,Fintype.sum_sum_type]
    rfl
  rw [eq]
  exact (rank_mul_le_left P Q).trans ((rank_le_card_width _).trans_eq (by simp))

variable [Fintype A]

theorem observe_add (a : A) (f g : Tensor (Arena d) A K) :
    Cut.value (ports d) (observe a (f+g)) ≤
      Cut.value (ports d) (observe a f) + Cut.value (ports d) (observe a g) :=
  rank_plus (Cut.flat (ports d) (observe a f)) (Cut.flat (ports d) (observe a g))

theorem observe_le (s : Bool) (a : A) (f : Tensor (Arena d) A K) :
    Cut.value (ports d) (observe a f) ≤ Cut.value (wall d s) f := by
  let M := Cut.flat (ports d) (observe a f)
  let W := Cut.flat (wall d s) f
  let col := fun y : Fin d → A => Sum.elim (fun _ : Slot d => a) y
  have eq : W.submatrix id col = if s then M.transpose else M := by
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      ext i j <;> apply congrArg f <;> funext t <;> rcases t with t | ⟨t,b⟩
    · rfl
    · cases b <;> rfl
    · rfl
    · cases b <;> rfl
  have le := Matrix.rank_submatrix_le W id col
  rw [eq] at le
  split at le
  · rwa [Matrix.rank_transpose] at le
  · exact le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
