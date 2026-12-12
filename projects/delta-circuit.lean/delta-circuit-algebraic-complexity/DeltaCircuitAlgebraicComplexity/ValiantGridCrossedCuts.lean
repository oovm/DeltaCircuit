import DeltaCircuitAlgebraicComplexity.ValiantGridReverseCut

/-! Two cuts can rule out opposite summands only if they agree on
one split coordinate and disagree on another. Internal sites are unrestricted. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {h g : Arena d → ℝ} {t u : ℝ}

def Faces (h : Arena d → ℝ) (t : ℝ) (e : Fin d) (b : Bool) : Prop :=
  h (tipAt e b) < t ∧ ¬h (tipAt e (!b)) < t

theorem Faces.unique {e : Fin d} {a b : Bool} (l : Faces h t e a) (r : Faces h t e b) :
    a = b := by
  cases a <;> cases b <;> first | rfl | exact (l.2 r.1).elim

theorem aligned_of_faces {σ : Fin d → Bool}
    (a : ∀ e b, Faces h t e b → σ e = b) : Aligned σ h t := by
  intro e he
  by_contra hn
  have f : Faces h t e (!(σ e)) := ⟨he,by simpa using hn⟩
  have eq := a e _ f
  cases q : σ e <;> simp [q] at eq

theorem incompatible_faces
    (bad : ∀ σ : Fin d → Bool, Aligned σ h t → ¬Aligned σ g u) :
    ∃ e b, Faces h t e b ∧ Faces g u e (!b) := by
  classical
  by_contra! no
  let σ := fun e => if Faces h t e true ∨ Faces g u e true then true else false
  apply bad σ
  · apply aligned_of_faces
    intro e b f
    cases b
    · exact ite_eq_right (fun a => a.elim (fun p => Bool.false_ne_true (f.unique p))
        (no e false f))
    · exact ite_eq_left (Or.inl f)
  · apply aligned_of_faces
    intro e b f
    cases b
    · exact ite_eq_right (fun a => a.elim (fun p => no e true p f)
        (fun p => Bool.false_ne_true (f.unique p)))
    · exact ite_eq_left (Or.inr f)

def Crossed (h : Arena d → ℝ) (t : ℝ) (g : Arena d → ℝ) (u : ℝ) : Prop :=
  ∃ i j, i ≠ j ∧ ∃ a b, Faces h t i a ∧ Faces g u i a ∧
    Faces h t j b ∧ Faces g u j (!b)

theorem crossed_of_incompatible
    (bad : ∀ σ : Fin d → Bool, Aligned σ h t →
      ¬Aligned σ g u ∧ ¬Aligned (reverseChoice σ) g u) : Crossed h t g u := by
  obtain ⟨j,b,hj,gj⟩ := incompatible_faces (fun σ a => (bad σ a).1)
  let q := fun i => if g i < u then (1:ℝ) else 0
  have flip (i) : q i < 1 ↔ ¬g i < u := by
    by_cases x : g i < u <;> simp [q,x]
  have ne (σ : Fin d → Bool) (s : Aligned σ h t) : ¬Aligned σ q 1 := by
    intro a
    apply (bad σ s).2
    intro e
    have f := a e
    rw [flip,flip] at f
    simp only [reverseChoice,Bool.not_not]
    exact of_not_not ∘ mt f ∘ not_not_intro
  obtain ⟨i,a,hi,gi⟩ := incompatible_faces ne
  have same : Faces g u i a := by
    unfold Faces at gi ⊢
    rw [flip,flip,Bool.not_not,not_not] at gi
    exact gi.symm
  refine ⟨i,j,?_,a,b,hi,same,hj,gj⟩
  intro eq
  subst j
  have e := (hi.unique hj).symm.trans (same.unique gj)
  cases b <;> contradiction

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
