import DeltaCircuitAlgebraicComplexity.ValiantWireProducts

/-! Global optimality among all wide cuts. The factor chosen for
replacement may be different at every index. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w b : ℕ}

abbrev Input (E : Type) (w : ℕ) := Ends E (Fin w)
abbrev Table (E K : Type) (w : ℕ) := Input E w → K

def piece (a : Ends E Bool) (o : Input E w) (u v : Table E K w) : Table E K w :=
  fun z => u (splice a z o) * v (splice a o z)

structure Least (m : ℕ) (o : Input E w) (a : I → Ends E Bool)
    (u v : I → Table E K w) : Prop where
  wide : ∀ i, m ≤ crossings (a i)
  total : ∀ z, agree K z = ∑ i, piece (a i) o (u i) (v i) z
  minimal : ∀ d, WireSum K E m w d → Fintype.card I ≤ d

theorem choose_minimum (h : WireSum K E m w b) (o : Input E w) :
    ∃ (H : Type) (_ : Fintype H) (a : H → Ends E Bool)
      (u v : H → Table E K w), Fintype.card H ≤ b ∧ Least m o a u v := by
  have ex : ∃ d, WireSum K E m w d := ⟨b,h⟩
  obtain ⟨H,fh,a,u,v,le,wide,eq⟩ := (products_iff o).mpr (Nat.find_spec ex)
  exact ⟨H,fh,a,u,v,le.trans (Nat.find_min' ex h),wide,eq,
    fun _ sum => le.trans (Nat.find_min' ex sum)⟩

/-- Keep the left factor if the flag is false, and the right one otherwise. -/
def replace (a : Ends E Bool) (o : Input E w) (u v : Table E K w) (s : Bool)
    (f : Table E K w) := if s then piece a o f v else piece a o u f

variable {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

/-- Even if all surviving partners may change at once, they cannot
reconstruct the target on a proper subset of the index set. -/
theorem Least.full (h : Least m o a u v) (S : Finset I) (side : I → Bool)
    (f : I → Table E K w)
    (eq : ∀ z, agree K z = ∑ i ∈ S, replace (a i) o (u i) (v i) (side i) (f i) z) :
    S = univ := by
  have cover : Products K E m w S.card o := by
    refine ⟨↥S,inferInstance,fun i => a i,
      fun i => if side i then f i else u i,fun i => if side i then v i else f i,
      (Fintype.card_coe S).le,fun i => h.wide i,fun z => ?_⟩
    rw [eq,← sum_finset_coe]
    apply sum_congr rfl
    intro i _
    cases e : side i <;> simp [replace,piece,e]
  exact eq_univ_of_card S (le_antisymm (card_le_univ _) (h.minimal _ ((products_iff o).mp cover)))

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
