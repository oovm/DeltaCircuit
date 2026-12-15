import DeltaCircuitAlgebraicComplexity.ValiantWireCrossTest
import DeltaCircuitAlgebraicComplexity.ValiantCrossUniversalGap

/-! Freeze all but two wires. On these wires all four orientations are allowed. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset
open scoped Classical

variable {K E I X : Type} [Field K] [Fintype I] {w : ℕ}
  {c : I → Ends E Bool} {o : Ends E (Fin w)} {a : Ends E Bool}

theorem free_charge (test : X → X → Ends E (Fin w)) (rev : Bool)
    (h : ∀ x y, test x y =
      if rev then splice a (test y y) (test x x) else splice a (test x x) (test y y)) :
    Charge a o test 1 := by
  let localPart (z : Ends E (Fin w)) (b : Bool) := if b then splice a o z else splice a z o
  refine ⟨Unit,Unit,inferInstance,inferInstance,fun _ => (),fun _ => (),
    fun x _ => localPart (test x x) rev,fun p => localPart (test p.2 p.2) (!rev),by simp,?_⟩
  cases rev
  · left
    intro x y
    rw [h x y]
    simp [localPart,splice_left,splice_right]
  · right
    intro x y
    rw [h x y]
    simp [localPart,splice_left,splice_right]

def twoPins (i j : E) (b : E → Fin w) (x y : Fin w × Fin w) : Ends E (Fin w) :=
  (fun k => if k = i then x.1 else if k = j then x.2 else b k,
   fun k => if k = i then y.1 else if k = j then y.2 else b k)

theorem twoPins_diag {i j : E} (ne : i ≠ j) (b : E → Fin w) (x y : Fin w × Fin w) :
    (twoPins i j b x y).1 = (twoPins i j b x y).2 ↔ x = y := by
  constructor
  · intro h
    exact Prod.ext (by simpa [twoPins] using congrFun h i)
      (by simpa [twoPins,Ne.symm ne] using congrFun h j)
  · rintro rfl
    rfl

theorem twoPins_charge {i j : E} (hi : a.1 i ≠ a.2 i) (hj : a.1 j ≠ a.2 j) :
    Charge a o (twoPins i j o.1) 1 ∨ Charge a o (twist (twoPins i j o.1)) 1 := by
  have ri : a.2 i = !(a.1 i) := by cases h : a.1 i <;> cases k : a.2 i <;> simp_all
  have rj : a.2 j = !(a.1 j) := by cases h : a.1 j <;> cases k : a.2 j <;> simp_all
  by_cases eq : a.1 i = a.1 j
  · left
    apply free_charge _ (a.1 j)
    intro x y
    apply Prod.ext <;> funext k <;> cases h : a.1 j <;>
      by_cases u : k = i <;> by_cases v : k = j <;>
      simp [twoPins,splice,u,v,ri,rj,eq,h]
  · right
    have other : a.1 i = !(a.1 j) := by cases h : a.1 i <;> cases k : a.1 j <;> simp_all
    have ne : j ≠ i := fun e => eq (congrArg a.1 e.symm)
    apply free_charge _ (a.1 j)
    intro x y
    apply Prod.ext <;> funext k <;> cases h : a.1 j <;>
      by_cases u : k = i <;> by_cases v : k = j <;>
      simp [twist,twoPins,splice,u,v,ri,rj,other,h,ne]

theorem Realizes.two_pins (h : Realizes K c o) {i j : E} (ne : i ≠ j)
    (hi : ∀ k, (c k).1 i ≠ (c k).2 i) (hj : ∀ k, (c k).1 j ≠ (c k).2 j)
    (big : 16 ≤ w) :
    2*w < Fintype.card I ∧ 331*w ≤ 150*Fintype.card I + 1081 := by
  obtain ⟨F,G,joint,le⟩ := h.paired _ (twoPins_diag ne o.1) (fun _ => 1)
    (fun k => twoPins_charge (hi k) (hj k))
  simp only [sum_const,card_univ,smul_eq_mul,mul_one] at le
  let : DecidableEq (Fin w) := fun a b => Classical.propDecidable (a = b)
  have a := joint.beyond_twice (by simp [big])
  have b := joint.both_sides (by simp; omega)
  simp only [Fintype.card_fin,min_self,max_self] at a b
  omega

theorem unit_of_two_pins [Fintype E] {i j : E} (ne : i ≠ j)
    (hi : ∀ k, (c k).1 i ≠ (c k).2 i) (hj : ∀ k, (c k).1 j ≠ (c k).2 j)
    (big : 16 ≤ w) (small : Fintype.card I ≤ 2*w ∨ 150*Fintype.card I + 1081 < 331*w) :
    (1 : Equations I E w) ∈ relations c o := by
  apply unit_iff_no_finite_solution.mpr
  intro L _ _ h
  have both := h.two_pins ne hi hj big
  omega

/-- No restrictions on orientations or cancellation for the two-wire table. -/
theorem two_wire_units (o : Ends (Fin 2) (Fin w)) (big : 16 ≤ w) :
    UnitTests (Fin 2) 2 w (2*w) o := by
  intro n le a wide
  have crosses (k : Fin n) (i : Fin 2) : (a k).1 i ≠ (a k).2 i := by
    have all : univ.filter (fun j => (a k).1 j ≠ (a k).2 j) = univ :=
      eq_of_subset_of_card_le (filter_subset _ _) (by simpa [crossings] using wide k)
    exact (mem_filter.mp (all.symm ▸ mem_univ i :
      i ∈ univ.filter (fun j => (a k).1 j ≠ (a k).2 j))).2
  exact unit_of_two_pins (show (0 : Fin 2) ≠ 1 by decide)
    (fun k => crosses k 0) (fun k => crosses k 1) big (.inl (by simpa using le))

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
