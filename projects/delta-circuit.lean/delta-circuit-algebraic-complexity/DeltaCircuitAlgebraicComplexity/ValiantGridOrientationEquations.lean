import DeltaCircuitAlgebraicComplexity.ValiantGridParityDual

/-! A split pair specifies one equation between an axis choice and a
per-term reversal. Unsplit pairs impose no condition. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {I : Type} {h : Arena d → ℝ} {t : ℝ} {σ : Fin d → Bool}

def faceBit (b : Bool) : ZMod 2 := if b then 1 else 0

def asFace (x : ZMod 2) : Bool := decide (x = 1)

theorem faceBit_asFace (x : ZMod 2) : faceBit (asFace x) = x := by
  rcases binary_cases x with rfl | rfl <;> simp [faceBit,asFace]

theorem faceBit_inj {a b : Bool} : faceBit a = faceBit b ↔ a = b := by
  cases a <;> cases b <;> simp [faceBit]

theorem faceBit_flip (b : Bool) : faceBit (!b) = 1 + faceBit b := by
  cases b <;> decide

theorem Aligned.face (a : Aligned σ h t) {e : Fin d} {b : Bool} (f : Faces h t e b) :
    σ e = b := by
  by_contra ne
  have eq : σ e = !b := by cases q : σ e <;> cases b <;> simp [q] at ne ⊢
  have k := a e
  rw [eq,Bool.not_not] at k
  exact f.2 (k f.1)

theorem compatible_equation :
    Compatible σ h t ↔ ∃ r : ZMod 2, ∀ e b, Faces h t e b →
      r + faceBit (σ e) = faceBit b := by
  constructor
  · rintro (a | a)
    · exact ⟨0,fun e b f => by rw [zero_add,a.face f]⟩
    · refine ⟨1,fun e b f => ?_⟩
      rw [← faceBit_flip]
      exact congrArg faceBit (a.face f)
  · rintro ⟨r,eq⟩
    rcases binary_cases r with rfl | rfl
    · left
      exact aligned_of_faces fun e b f => faceBit_inj.mp ((zero_add _).symm.trans (eq e b f))
    · right
      exact aligned_of_faces fun e b f => faceBit_inj.mp ((faceBit_flip _).trans (eq e b f))

abbrev Incidence (g : I → Arena d → ℝ) (u : I → ℝ) :=
  {a : I × Fin d × Bool // Faces (g a.1) (u a.1) a.2.1 a.2.2}

def incidenceMap (g : I → Arena d → ℝ) (u : I → ℝ) :
    ((I ⊕ Fin d) → ZMod 2) →ₗ[ZMod 2] (Incidence g u → ZMod 2) where
  toFun x a := x (.inl a.val.1) + x (.inr a.val.2.1)
  map_add' x y := by funext a; simp only [Pi.add_apply]; abel
  map_smul' r x := by funext a; simp [mul_add]

def faceLabels (g : I → Arena d → ℝ) (u : I → ℝ) (a : Incidence g u) :=
  faceBit a.val.2.2

theorem joint_iff_equations (g : I → Arena d → ℝ) (u : I → ℝ) :
    (∃ σ, ∀ i, Compatible σ (g i) (u i)) ↔
      ∃ x, incidenceMap g u x = faceLabels g u := by
  constructor
  · rintro ⟨s,hs⟩
    choose r hr using fun i => compatible_equation.mp (hs i)
    refine ⟨Sum.elim r (fun e => faceBit (s e)),?_⟩
    funext a
    exact hr _ _ _ a.property
  · rintro ⟨x,hx⟩
    refine ⟨fun e => asFace (x (.inr e)),fun i => compatible_equation.mpr ?_⟩
    refine ⟨x (.inl i),fun e b f => ?_⟩
    rw [faceBit_asFace]
    exact congrFun hx ⟨(i,e,b),f⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
