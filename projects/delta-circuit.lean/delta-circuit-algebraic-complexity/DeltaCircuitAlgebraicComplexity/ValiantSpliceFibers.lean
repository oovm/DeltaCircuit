import DeltaCircuitAlgebraicComplexity.ValiantSpliceConflict

/-! A splice displays one state at every edge, and both states on
crossing edges. Store just the missing states to distinguish preimages. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live
open Finset
open scoped Classical

variable {Q K : Type} [Field K] {d p m : ℕ} {S : Finset (Fin d)} {c : ℕ → Bool}

def unused (c : ℕ → Bool) (x y : PathWord Q d) (i : Fin d) :=
  if c i.val then x i else y i

theorem recover_pair (a b : Q) (sub : S ⊆ across d c) {x y u v : PathWord Q d}
    (eq : splice a b c x y = splice a b c u v)
    (extra : ∀ i ∉ S, unused c x y i = unused c u v i) : x = u ∧ y = v := by
  have same (i : Fin d) : x i = u i ∧ y i = v i := by
    have left := congrArg Prod.fst (congrFun eq i.val)
    by_cases h : i ∈ S
    · have right := congrArg Prod.snd (congrFun eq (i.val+1))
      have change := (mem_filter.mp (sub h)).2
      cases s : c i.val <;> cases t : c (i.val+1) <;>
        simp [splice,legal,extend,s,t,i.isLt] at left right change <;> exact ⟨by assumption,by assumption⟩
    · have right := extra i h
      cases s : c i.val <;> simp [splice,legal,extend,unused,s,i.isLt] at left right <;>
        exact ⟨by assumption,by assumption⟩
  exact ⟨funext fun i => (same i).1,funext fun i => (same i).2⟩

variable [Fintype Q]

theorem fiber_bound (a b : Q) (sub : S ⊆ across d c)
    (X : Type) [Fintype X] (x y : X → PathWord Q d)
    (inj : ∀ i j, x i = x j → y i = y j → i = j)
    (A : Finset (Input Q)) (mem : ∀ i, splice a b c (x i) (y i) ∈ A) :
    Fintype.card X ≤ A.card * Fintype.card Q ^ (d-S.card) := by
  let pack : X → ↥A × ({i // i ∉ S} → Q) := fun i =>
    (⟨splice a b c (x i) (y i),mem i⟩,fun j => unused c (x i) (y i) j.val)
  have one : Function.Injective pack := by
    intro i j eq
    have h := recover_pair (x := x i) (y := y i) (u := x j) (v := y j) a b sub
      (congrArg (fun z => z.1.val) eq) (fun k hk => congrArg (fun z => z.2 ⟨k,hk⟩) eq)
    exact inj i j h.1 h.2
  simpa [Fintype.card_fun,Fintype.card_subtype_compl] using Fintype.card_le_of_injective pack one

theorem mass_bound_on (a b : Q) (sub : S ⊆ across d c) (F : Input Q → K)
    (A : Finset (Input Q)) (all : ∀ x y : PathWord Q d, let z := splice a b c x y
      S.card < (faults d z).card + p → F z ≠ 0 → z ∈ A) :
    mass (view a b d c F) (near S p) ≤ A.card * Fintype.card Q ^ (d-S.card) := by
  let M := view a b d c F
  let X := Σ x : ↥(diagonal M), ↥(outside M (near S p) x.val)
  have card : Fintype.card X = mass M (near S p) := by
    simp only [X,Fintype.card_sigma,Fintype.card_coe,mass]
    exact sum_coe_sort _ (fun x => (outside M (near S p) x).card)
  rw [← card]
  apply fiber_bound a b sub X (fun i => i.1.val) (fun i => i.2.val) _ A
  · intro i
    obtain ⟨_,nz,away⟩ := outside_mem i.2.property
    exact all _ _ (far sub a b away) nz
  · rintro ⟨x,y⟩ ⟨u,v⟩ h k
    have same : x = u := Subtype.ext h
    subst u
    exact congrArg (Sigma.mk x) (Subtype.ext k)

theorem mass_bound (a b : Q) (sub : S ⊆ across d c) (F : Input Q → K)
    (A : Finset (Input Q)) (all : ∀ z, S.card < (faults d z).card + p → F z ≠ 0 → z ∈ A) :
    mass (view a b d c F) (near S p) ≤ A.card * Fintype.card Q ^ (d-S.card) :=
  mass_bound_on a b sub F A fun _ _ => all _

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live
