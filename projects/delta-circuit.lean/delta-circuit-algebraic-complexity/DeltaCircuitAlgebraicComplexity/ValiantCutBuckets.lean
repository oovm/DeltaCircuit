import DeltaCircuitAlgebraicComplexity.ValiantSpliceConflict

/-! Coalesce all contributions assigned to one cut before testing for an
error. Assignments may be chosen after seeing every local function. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live
open Finset Mixed Profile
open scoped Classical

variable {J Q K : Type} [Field K] [Fintype J] {a b : Q} {d m p : ℕ}
  {f : J → Input Q → K} {r : J → ℕ}

omit [Fintype J] in
theorem separated_batch {X Y : Type} {F : J → X → Y → K} (S : Finset J)
    (h : ∀ i ∈ S, Separated (F i) (r i)) :
    Separated (fun x y => ∑ i ∈ S, F i x y) (∑ i ∈ S, r i) := by
  induction S using Finset.induction_on with
  | empty => simpa using (Separated.zero (X := X) (Y := Y) (K := K))
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

abbrev Color := ℕ → Bool

def bucket (c : J → Color) (f : J → Input Q → K) (u : Color) (z : Input Q) :=
  ∑ i with c i = u, f i z

def labels (c : J → Color) := univ.image c

theorem regroup {A : Type} [AddCommMonoid A] (c : J → Color) (g : J → A) :
    (∑ u : ↥(labels c), ∑ i with c i = u.val, g i) = ∑ i, g i := by
  rw [sum_coe_sort (labels c) (fun u => ∑ i with c i = u, g i)]
  exact sum_fiberwise_of_maps_to (fun i hi => mem_image.mpr ⟨i,hi,rfl⟩) g

variable [Fintype Q]

theorem bucket_conflict (c : J → Color)
    (wide : ∀ i, m ≤ (across d (c i)).card)
    (low : ∀ i, Separated (view a b d (c i) (f i)) (r i))
    (eq : ∀ e, target K (List.range (d+1)) a b e = ∑ j, f j e)
    (hp : p ≤ m) (hd : m ≤ d) (few : (∑ j, r j) * m.choose p < Fintype.card Q ^ p) :
    ∃ (u v : Color) (x y : PathWord Q d), let z := splice a b u x y
      u ∈ labels c ∧ v ∈ labels c ∧ u ≠ v ∧
      bucket c f u (legal a b x) ≠ 0 ∧ bucket c f u (legal a b y) ≠ 0 ∧
      m < (faults d z).card + p ∧ bucket c f u z ≠ 0 ∧ bucket c f v z ≠ 0 := by
  let F := fun u : ↥(labels c) => bucket c f u.val
  let R := fun u : ↥(labels c) => ∑ i with c i = u.val, r i
  have add (e) : target K (List.range (d+1)) a b e = ∑ u, F u e :=
    (eq e).trans (regroup c (fun i => f i e)).symm
  have paths (x : PathWord Q d) : ∑ u, F u (legal a b x) ≠ 0 := by
    rw [← add,clean]
    exact one_ne_zero
  have le (u : ↥(labels c)) : m ≤ (across d u.val).card := by
    obtain ⟨i,_,same⟩ := mem_image.mp u.property
    rw [← same]
    exact wide i
  choose S sub size using fun u => exists_subset_card_eq (le u)
  have cost (u : ↥(labels c)) : Separated (view a b d u.val (F u)) (R u) := by
    apply separated_batch (F := fun i => view a b d u.val (f i)) (r := r)
    intro i hi
    rw [← (mem_filter.mp hi).2]
    exact low i
  have small : (∑ u, R u) * m.choose p < Fintype.card Q ^ p := by
    unfold R
    rw [regroup]
    exact few
  have pos := forced S size cost paths (hp.trans hd) small
  obtain ⟨u,x,y,dx,dy,nz,large⟩ := witness size sub pos
  obtain ⟨_,v,ne,live⟩ := cancel_at add (card_pos.mp (by omega)) nz
  exact ⟨u.val,v.val,x,y,u.property,v.property,fun h => ne (Subtype.ext h.symm),
    dx,dy,large,nz,live⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Live
