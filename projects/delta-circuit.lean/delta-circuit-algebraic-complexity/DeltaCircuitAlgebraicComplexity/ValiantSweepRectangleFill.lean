import DeltaCircuitAlgebraicComplexity.ValiantSweepEliminate

/-! A partial table whose holes close under three corners can be
completed at quadratic cost in the largest fully specified rectangle. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open scoped Classical

variable {X Y K : Type} [Field K] {F : X → Y → K} {R : X → Y → Prop} {n : ℕ}

def RectangleLimit (R : X → Y → Prop) (F : X → Y → K) (n : ℕ) : Prop :=
  ∀ (L : X → Prop) (T : Y → Prop), (∀ x y, L x → T y → R x y) →
    ∃ r, r ≤ n ∧ Separated (masked L T F) r

def ClosedHoles (R : X → Y → Prop) : Prop :=
  ∀ x u y v, ¬ R x v → ¬ R u v → ¬ R u y → ¬ R x y

theorem rectangle_drop (small : RectangleLimit R F (n+1)) {a : X} {b : Y}
    (ab : R a b) (nz : F a b ≠ 0) :
    RectangleLimit R (masked (fun x => R x b) (R a) (pivotRest F a b)) n := by
  intro L T ok
  let P := fun x => (L x ∧ R x b) ∨ x = a
  let Q := fun y => (T y ∧ R a y) ∨ y = b
  have all : ∀ x y, P x → Q y → R x y := by
    intro x y hx hy
    rcases hx with ⟨l,xb⟩ | rfl <;> rcases hy with ⟨t,ay⟩ | rfl
    · exact ok _ _ l t
    · exact xb
    · exact ay
    · exact ab
  obtain ⟨r,le,cost⟩ := small P Q all
  have pa : P a := Or.inr rfl
  have qb : Q b := Or.inr rfl
  have val : masked P Q F a b = F a b := by simp [masked,pa,qb]
  obtain ⟨s,lt,rest⟩ := pivot_drop cost a b (by rwa [val])
  let A := fun x => L x ∧ R x b
  let B := fun y => T y ∧ R a y
  have same : masked L T (masked (fun x => R x b) (R a) (pivotRest F a b)) =
      masked A B (pivotRest (masked P Q F) a b) := by
    funext x y
    by_cases l : L x ∧ R x b
    · by_cases t : T y ∧ R a y
      · have px : P x := Or.inl l
        have qy : Q y := Or.inl t
        simp [masked,A,B,pivotRest,l.1,l.2,t.1,t.2,px,qy,pa,qb]
      · by_cases h : T y
        · have h' : ¬ R a y := fun h' => t ⟨h,h'⟩
          simp [masked,B,h']
        · simp [masked,B,h]
    · by_cases h : L x
      · have h' : ¬ R x b := fun h' => l ⟨h,h'⟩
        simp [masked,A,h']
      · simp [masked,A,h]
  rw [same]
  exact ⟨s,by omega,masked_cost A B rest⟩

theorem rectangle_fill (holes : ClosedHoles R) (small : RectangleLimit R F n) :
    ∃ (H : X → Y → K) (r : ℕ), r ≤ n*(n+2) ∧ Separated H r ∧
      ∀ x y, R x y → H x y = F x y := by
  induction n generalizing F with
  | zero =>
    refine ⟨_,0,le_rfl,Separated.zero,?_⟩
    intro x y xy
    obtain ⟨r,le,I,inst,u,v,card,eq⟩ := small (· = x) (· = y) (by rintro _ _ rfl rfl; exact xy)
    have empty : IsEmpty I := Fintype.card_eq_zero_iff.mp (by omega)
    simpa [masked] using (eq x y).symm
  | succ n ih =>
    by_cases hit : ∃ a b, R a b ∧ F a b ≠ 0
    · obtain ⟨a,b,ab,nz⟩ := hit
      let P := fun x => R x b
      let Q := R a
      let U := fun y => ∀ x, ¬ P x → R x y
      let V := fun x => P x ∧ ∀ y, ¬ Q y → R x y
      obtain ⟨s,hs,rows⟩ := small (fun x => ¬ P x) U (fun x y hx hy => hy x hx)
      obtain ⟨t,ht,cols⟩ := small V (fun y => ¬ Q y) (fun x y hx hy => hx.2 y hy)
      obtain ⟨H,r,hr,cost,same⟩ := ih (rectangle_drop small ab nz)
      have one := masked_cost P Q (Separated.single (fun x => F x b) (fun y => (F a b)⁻¹ * F a y))
      refine ⟨_,_,?_,((cost.add one).add rows).add cols,?_⟩
      · rw [show (n+1)*(n+1+2) = n*(n+2)+1+(n+1)+(n+1) by ring]
        omega
      intro x y xy
      rw [same x y xy]
      by_cases hx : P x
      · by_cases hy : Q y
        · simp [P,Q] at hx hy
          simp [masked,P,Q,hx,hy,pivotRest]
        · have vx : V x := ⟨hx,fun v hv => Classical.byContradiction fun xv =>
            holes x a y v xv hv hy xy⟩
          have ay : ¬ R a y := hy
          simp [masked,hx,hy,vx,ay]
      · have uy : U y := fun u hu => Classical.byContradiction fun uy =>
          holes x u y b hx hu uy xy
        have nv : ¬ V x := fun v => hx v.1
        have xb : ¬ R x b := hx
        simp [masked,hx,uy,nv,xb]
    · push Not at hit
      exact ⟨_,0,Nat.zero_le _,Separated.zero,fun x y xy => (hit x y xy).symm⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
