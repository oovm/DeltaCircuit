import DeltaCircuitAlgebraicComplexity.ValiantGridCoefficients

/-! Two independently legal records paste to a single global assignment
exactly when the two sides agree on the edges crossing the cut. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
open LocalWitness MvPolynomial

variable {n : ℕ}
abbrev Cut (n : ℕ) := Vertex n → Bool
abbrev Assignment (n : ℕ) := Edge n → Bool

def source : Edge n → Vertex n
  | (axis,i,j) => point axis i.castSucc j

def target : Edge n → Vertex n
  | (axis,i,j) => point axis i.succ j

def cross (c : Cut n) (a : Edge n) := c (source a) ≠ c (target a)

def paste (c : Cut n) (x y : Assignment n) : Record n :=
  fun v => if c v then view x v else view y v

def combine (c : Cut n) (x y : Assignment n) : Assignment n :=
  fun a => if c (source a) then x a else y a

theorem ends (e : Assignment n) (a : Edge n) :
    view e (source a) (a.1,true) = e a ∧ view e (target a) (a.1,false) = e a := by
  rcases a with ⟨axis,i,j⟩
  exact ⟨recover _ _ _ _,by
    change view e (point axis i.succ j) (axis,false) = _
    rw [view,Function.comp_apply,(shared axis i j).2,value]⟩

theorem incident_along (axis : Bool) (i j : Fin (n+1)) (f : Bool) (a : Edge n)
    (h : along axis i j f = some a) :
    point axis i j = source a ∨ point axis i j = target a := by
  cases f with
  | false =>
    simp only [along,Bool.false_eq_true,↓reduceIte] at h
    split at h
    · rename_i pos
      obtain rfl := Option.some.inj h
      right
      exact congrArg (fun k => point axis k j) (Fin.ext (by simp; omega))
    · contradiction
  | true =>
    simp only [along,↓reduceIte] at h
    split at h
    · obtain rfl := Option.some.inj h
      exact .inl rfl
    · contradiction

theorem incident (v : Vertex n) (p : Port) (a : Edge n) (h : wire n v p = some a) :
    v = source a ∨ v = target a := by
  rcases v with ⟨i,j⟩
  rcases p with ⟨axis,f⟩
  cases axis
  · exact incident_along false i j f a h
  · exact incident_along true j i f a h

theorem paste_iff (c : Cut n) (x y : Assignment n) :
    (∃ e, view e = paste c x y) ↔ ∀ a, cross c a → x a = y a := by
  constructor
  · rintro ⟨e,eq⟩ a ha
    have same := (ends e a).1.trans (ends e a).2.symm
    rw [eq,paste,paste] at same
    unfold cross at ha
    cases hs : c (source a) <;> cases ht : c (target a) <;>
      simp [hs,ht,(ends x a).1,(ends x a).2,(ends y a).1,(ends y a).2] at same ha
    · exact same.symm
    · exact same
  · intro ok
    refine ⟨combine c x y,?_⟩
    funext v p
    rw [paste]
    split <;> rename_i hv <;> simp only [view,Function.comp_apply] <;>
      cases h : wire n v p with
      | none => rfl
      | some a =>
        have inc := incident v p a h
        simp only [value,combine]
        split <;> rename_i hs
        all_goals first | rfl | exact ok a (by unfold cross; grind) | exact (ok a (by unfold cross; grind)).symm

open scoped Classical in
theorem pasted_coeff (K : Type) [Field K] (c : Cut n) (x y : Assignment n) :
    (partition K (wire n)).coeff (addr (paste c x y)) =
      if ∀ a, cross c a → x a = y a then 1 else 0 := by
  simp only [record_read,paste_iff]

end DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
