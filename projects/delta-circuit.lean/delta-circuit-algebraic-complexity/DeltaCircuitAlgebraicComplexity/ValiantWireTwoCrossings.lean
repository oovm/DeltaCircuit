import DeltaCircuitAlgebraicComplexity.ValiantWireTwoBlocks
import DeltaCircuitAlgebraicComplexity.ValiantWireLayerLimit

/-! Any two common crossings suffice. Directions can be arbitrary on
both wires, and the list need neither be optimal nor have distinct cuts. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

omit [Fintype E] in
theorem singleton_run (c : Ends E Bool) (x : E) (split : c.1 x ≠ c.2 x) :
    runs c {x} (c.1 x) := by
  intro e he
  obtain rfl : e = x := he
  refine ⟨rfl,?_⟩
  cases h : c.1 e <;> cases g : c.2 e <;> simp_all

theorem two_crossings (h : Realizes K a o) (x y : E) (diff : x ≠ y)
    (split : ∀ i, (a i).1 x ≠ (a i).2 x ∧ (a i).1 y ≠ (a i).2 y)
    (six : 6 ≤ w) : 331 * w ≤ 150 * Fintype.card I + 1081 := by
  have dis : Disjoint ({x} : Set E) {y} := Set.disjoint_singleton.mpr diff
  have dirs (i : I) : twoRuns (a i) {x} {y} :=
    ⟨_,_,singleton_run _ _ (split i).1,singleton_run _ _ (split i).2⟩
  have hi := full_two_blocks h _ _ dis dirs (by simpa using six)
  simp at hi
  omega

theorem unit_two_crossings (x y : E) (diff : x ≠ y)
    (split : ∀ i, (a i).1 x ≠ (a i).2 x ∧ (a i).1 y ≠ (a i).2 y)
    (six : 6 ≤ w) (small : 150 * Fintype.card I + 1081 < 331 * w) :
    (1 : Equations I E w) ∈ relations a o :=
  unit_iff_no_finite_solution.mpr fun _ _ _ h =>
    (not_lt_of_ge (two_crossings h x y diff split six)) small

theorem all_directions_bound [Nontrivial E] (s : I → E → Bool)
    (h : Realizes K (fun i => (s i,fun e => !(s i e))) o)
    (six : 6 ≤ w) : 331 * w ≤ 150 * Fintype.card I + 1081 := by
  obtain ⟨x,y,diff⟩ := exists_pair_ne E
  exact two_crossings h x y diff (fun i => by simp) six

/-- Up to twice the alphabet size, even repetitions of the directions
from the layer obstruction cannot realize equality. -/
theorem no_double_budget [Nontrivial E] (s : I → E → Bool)
    (big : 35 ≤ w) (small : Fintype.card I ≤ 2*w) :
    ¬ Realizes K (fun i => (s i,fun e => !(s i e))) o := by
  intro h
  have hi := all_directions_bound s h (by omega)
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
