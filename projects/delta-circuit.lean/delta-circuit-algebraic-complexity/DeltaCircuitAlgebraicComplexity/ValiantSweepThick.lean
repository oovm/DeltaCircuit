import DeltaCircuitAlgebraicComplexity.ValiantSweepSimultaneous

/-! At one common path all active pairs have large diagonal support.
Consequently their full and wrong readings cannot both be cheap on
the same cut. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J Q K : Type} [Field K] [Fintype J] [Fintype Q]
  {a b : Q} {d m n l : ℕ} {g : J → Ports Q d → K} {c : J → Side} {R : J → J → Prop}

def Thick (f : Ports Q d → K) (m l : ℕ) : Prop :=
  l * Fintype.card Q ^ (d-m) < (live line f).card

theorem common_path
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ j, g j z)
    (root : ∀ i, c i 0 = true) (large : ∀ i, m ≤ (boundary (c i) d).card)
    (cheap : ∀ i j, ¬ Expensive (mixedRow g R i j) (c i) n)
    (hd : m ≤ d) (few : Fintype.card J ^ 2 * (n+l) < Fintype.card Q ^ m) :
    ∃ x : PathWord Q d, x ∉ exceptions g R ∧
      ∀ i j, g i (line x) ≠ 0 → g j (line x) ≠ 0 → Thick (g i * g j) m l := by
  let B := l * Fintype.card Q ^ (d-m)
  let E := fun p : J × J => if Thick (g p.1 * g p.2) m l then ∅
    else live line (g p.1 * g p.2)
  have small (p : J × J) (_ : p ∈ univ) : (E p).card ≤ B := by
    unfold E
    split
    · simp
    next h => exact le_of_not_gt h
  have cnt := card_biUnion_le_card_mul univ E B small
  rw [card_univ,Fintype.card_prod,← sq] at cnt
  let A := exceptions g R ∪ univ.biUnion E
  have size : A.card < (univ : Finset (PathWord Q d)).card := by
    apply lt_of_le_of_lt ((card_union_le _ _).trans
      (Nat.add_le_add (exceptions_bound eq root large cheap) cnt))
    let _ : Nonempty Q := ⟨a⟩
    have gap := Nat.mul_lt_mul_of_pos_right few (pow_pos (Fintype.card_pos (α := Q)) (d-m))
    rw [← pow_add,Nat.add_sub_of_le hd,mul_add,add_mul] at gap
    rw [card_univ,Fintype.card_fun,Fintype.card_fin]
    unfold B
    rwa [← mul_assoc (Fintype.card J ^ 2) l]
  obtain ⟨x,_,out⟩ := not_subset.mp (fun h => size.not_ge (card_le_card h))
  refine ⟨x,fun h => out (mem_union_left _ h),?_⟩
  intro i j hi hj
  by_contra thin
  apply out
  apply mem_union_right
  refine mem_biUnion.mpr ⟨(i,j),mem_univ _,?_⟩
  simp only [E,ite_eq_right thin]
  exact mem_filter.mpr ⟨mem_univ _,mul_ne_zero hi hj⟩

theorem full_forces_wrong (a : Q) {e : Side} {f : Ports Q d → K}
    (root : e 0 = true) (large : m ≤ (boundary e d).card)
    (many : Thick f m (n+n)) (low : ¬ Expensive f e n) :
    Expensive (wrongPart f) e n := by
  unfold Expensive at low
  push Not at low
  obtain ⟨s,hs,le⟩ := low
  intro r hr
  apply lt_of_not_ge
  intro small
  let H := fun z => f z + (-1 : K) * wrongPart f z
  have neg : Separated (fun x y => (-1 : K) * wrongPart f (join e x y)) r := by
    have one := Separated.single (fun _ : Ports Q d => (-1 : K)) (fun _ : Ports Q d => (1 : K))
    simpa only [mul_one,one_mul] using one.mul hr
  have cost : Separated (fun x y => H (join e x y)) (s+r) := hs.add neg
  have zero (z) (off : Off z) : H z = 0 := by simp [H,wrongPart,off]
  have same : live line H = live line f := by
    ext x
    have diag : ¬ Off (line x) := fun h => h rfl
    have sameAt : H (line x) = f (line x) := by simp [H,wrongPart,diag]
    exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,sameAt ▸ (mem_filter.mp h).2⟩,
      fun h => mem_filter.mpr ⟨mem_univ _,by rw [sameAt]; exact (mem_filter.mp h).2⟩⟩
  have bound := one_diagonal a root large cost zero
  rw [same] at bound
  exact many.not_ge (bound.trans (Nat.mul_le_mul_right _ (Nat.add_le_add le small)))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
