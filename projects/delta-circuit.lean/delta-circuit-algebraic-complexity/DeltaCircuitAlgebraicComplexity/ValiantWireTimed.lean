import DeltaCircuitAlgebraicComplexity.ValiantWireSchedule

/-! Recover a schedule directly from the two sides of every cut. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset Peel
open scoped Classical

variable {K J D I : Type} [Field K] [Fintype I] {w : ℕ}
  {c : I → Ends (J × D) Bool} {o : Ends (J × D) (Fin w)}
  {time : J → ℕ} {d : I → J} {b : I → Bool}

/-- Rows can tie with the target, but every other column read by the
selected factor must be earlier. All columns are read as whole blocks. -/
structure Timed (c : I → Ends (J × D) Bool) (time : J → ℕ) (d : I → J)
    (b : I → Bool) (B : I → J → Prop) : Prop where
  rows : ∀ i j e, (c i).1 (j,e) = b i → j ≠ d i ∧ time j ≤ time (d i)
  block : ∀ i j e, (c i).2 (j,e) = b i ↔ B i j
  cols : ∀ i j, B i j → j = d i ∨ time j < time (d i)
  seen : ∀ i, B i (d i)

variable {B : I → J → Prop} [Fintype J] [Fintype D]

omit [Fintype I] [Fintype D] [Field K] in
theorem view_factor (a : Ends (J × D) Bool) (s : Bool) (P R : J → Prop)
    (u : Ends (J × D) (Fin w) → K) (row : ∀ j e, a.1 (j,e) = s → P j)
    (col : ∀ j e, a.2 (j,e) = s → R j) :
    Local univ P R (fun x y : J → D → Fin w => u (sideView a o s (blocks x y))) := by
  intro x y X Y hx hy
  apply congrArg u
  apply Prod.ext
  · funext ⟨j,e⟩
    specialize row j e
    by_cases h : a.1 (j,e) = s
    · have eq := hx j (mem_univ _) (row h)
      cases s <;> simp [sideView,splice,blocks,h,eq]
    · cases s <;> cases t : a.1 (j,e) <;> simp [sideView,splice,t] at h ⊢
  · funext ⟨j,e⟩
    specialize col j e
    by_cases h : a.2 (j,e) = s
    · have eq := hy j (mem_univ _) (col h)
      cases s <;> simp [sideView,splice,blocks,h,eq]
    · cases s <;> cases t : a.2 (j,e) <;> simp [sideView,splice,t] at h ⊢

theorem Realizes.timed (h : Realizes K c o) (plan : Timed c time d b B) :
    ∃ k : ℕ, w ^ Fintype.card D ≤ Fintype.card {i : I // time (d i) = k} := by
  let A (i : I) (j : J) := ∃ e, (c i).1 (j,e) = b i
  have order : Schedule time d A B :=
    ⟨fun i j ⟨e,he⟩ => plan.rows i j e he,plan.cols,plan.seen⟩
  obtain ⟨u,v,eq⟩ := h
  let U (i : I) (x y : J → D → Fin w) :=
    (if b i then v i else u i) (sideView (c i) o (b i) (blocks x y))
  let V (i : I) (x y : J → D → Fin w) :=
    (if b i then u i else v i) (sideView (c i) o (!(b i)) (blocks x y))
  have all : Stage K (D → Fin w) time d A B 0 := by
    refine ⟨U,V,?_,?_,?_⟩
    · intro i
      rw [show alive time 0 = univ by simp [alive]]
      exact view_factor _ _ _ _ _ (fun _ e h => ⟨e,h⟩) (fun j e => (plan.block i j e).mp)
    · intro i
      rw [show alive time 0 = univ by simp [alive]]
      refine view_factor _ _ _ _ _ (fun _ _ _ => trivial) ?_
      intro j e side seen
      have both := side.symm.trans ((plan.block i j e).mpr seen)
      cases t : b i <;> simp [t] at both
    · intro x y
      have diag : (∀ k ∈ alive time 0, x k = y k) ↔ (blocks x y).1 = (blocks x y).2 := by
        constructor
        · intro e
          funext ⟨j,t⟩
          exact congrFun (e j (by simp [alive])) t
        · intro e k _
          exact funext fun t => congrFun e (k,t)
      trans agree K (blocks x y)
      · unfold delta agree
        by_cases h : (blocks x y).1 = (blocks x y).2
        · rw [ite_eq_left (diag.mpr h),ite_eq_left h]
        · rw [ite_eq_right (mt diag.mp h),ite_eq_right h]
      rw [eq]
      apply sum_congr rfl
      intro i _
      cases h : b i <;> simp [U,V,sideView,h,mul_comm]
  simpa only [Fintype.card_fun,Fintype.card_fin] using crowded all order

theorem unit_of_timed (plan : Timed c time d b B)
    (small : ∀ k, Fintype.card {i : I // time (d i) = k} < w ^ Fintype.card D) :
    (1 : Equations I (J × D) w) ∈ relations c o := by
  apply unit_iff_no_finite_solution.mpr
  intro L _ _ h
  obtain ⟨k,le⟩ := h.timed plan
  exact (not_lt_of_ge le) (small k)

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
