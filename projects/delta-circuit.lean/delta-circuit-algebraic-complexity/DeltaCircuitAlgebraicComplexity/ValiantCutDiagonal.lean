import DeltaCircuitAlgebraicComplexity.ValiantCutConstantSide

/-! For a nonempty recipient set the cut rank is the label dimension
exactly when both sides receive it. The test depends only on sides. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut

variable {I L R A K : Type} [Field K] (e : L ⊕ R ≃ I)

def side (i : I) : Bool := Sum.elim (fun _ => false) (fun _ => true) (e.symm i)

def crosses (S : I → Prop) : Prop := (∃ l, S (e (.inl l))) ∧ (∃ r, S (e (.inr r)))

theorem crosses_of_ne {S : I → Prop} {i j : I} (hi : S i) (hj : S j)
    (ne : side e i ≠ side e j) : crosses e S := by
  obtain ⟨l | r, rfl⟩ := e.surjective i <;> obtain ⟨l' | r', rfl⟩ := e.surjective j
  · simp [side] at ne
  · exact ⟨⟨l,hi⟩,⟨r',hj⟩⟩
  · exact ⟨⟨l',hj⟩,⟨r,hi⟩⟩
  · simp [side] at ne

theorem no_cross {S : I → Prop} (h : ∀ i j, S i → S j → side e i = side e j) :
    ¬crosses e S := by
  rintro ⟨⟨l,hl⟩,⟨r,hr⟩⟩
  have eq := h _ _ hl hr
  simp [side] at eq

variable [Fintype R] [DecidableEq R] [Fintype A]

theorem share_across (K : Type) [Field K] (a : A) {S : I → Prop} (h : crosses e S) :
    value e (array K (share a S)) = Fintype.card A := by
  obtain ⟨⟨l,hl⟩,⟨r,hr⟩⟩ := h
  apply word_exact
  · intro x y eq
    simpa [left, share, hl] using congrFun eq l
  · intro x y eq
    simpa [right, share, hr] using congrFun eq r

theorem share_local_le (K : Type) [Field K] (a : A) {S : I → Prop} (h : ¬crosses e S) :
    value e (array K (share a S)) ≤ 1 := by
  by_cases hl : ∃ l, S (e (.inl l))
  · have hr : ¬∃ r, S (e (.inr r)) := fun hr => h ⟨hl,hr⟩
    push Not at hr
    apply right_constant e K _ (fun _ => a)
    intro b
    funext r
    simp [right, share, hr r]
  · push Not at hl
    apply left_constant e K _ (fun _ => a)
    intro b
    funext l
    simp [left, share, hl l]

variable [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I] [Nonempty I]

open scoped Classical in
theorem share_rank (K : Type) [Field K] (a : A) {S : I → Prop} (h : ∃ i, S i) :
    value e (array K (share a S)) = if crosses e S then Fintype.card A else 1 := by
  split
  · next hx => exact share_across e K a hx
  · next hx => exact le_antisymm (share_local_le e K a hx) (positive e (share_ne K a h))

theorem local_free (K : Type) [Field K] (α : ℝ) (hα : 0 ≤ α) (a : A)
    {S : I → Prop} (h : ¬crosses e S) :
    (cost e K α hα).val (array K (share a S)) = 0 := by
  have le := share_local_le e K a h
  have cases : value e (array K (share a S)) = 0 ∨ value e (array K (share a S)) = 1 := by
    omega
  rcases cases with z | z <;> simp [cost, z]

theorem wire_price {d : ℕ} (e : L ⊕ R ≃ Site d) (K : Type) [Field K]
    (α : ℝ) (hα : 0 ≤ α) (a : A) (i j : Site d) :
    (cost e K α hα).val (array K (wire a i j)) =
      if side e i = side e j then 0 else α * Real.log (Fintype.card A) := by
  unfold wire
  split
  · next h =>
      apply local_free
      apply no_cross
      rintro x y (rfl | rfl) (rfl | rfl) <;> first | rfl | exact h | exact h.symm
  · next h =>
      have cross := crosses_of_ne e (S := fun k => k = i ∨ k = j)
        (Or.inl rfl) (Or.inr rfl) h
      simp only [cost, share_across e K a cross]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Cut
