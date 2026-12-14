import DeltaCircuitAlgebraicComplexity.ValiantBlockExceptions
import DeltaCircuitAlgebraicComplexity.ValiantCoefficientRepair

/-! Repair a candidate-dependent set of incorrect unit-vector values.
The repair uses no exceptional blocks, even when added to a polynomial
whose exceptional positions differ across terms. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.BlockRead
open MvPolynomial Finset
open scoped Classical

variable {I A K : Type} [DecidableEq I] [DecidableEq A] [Fintype I] [Fintype A] [Field K]

def mistakes (p : Poly I A K) (target : (I → A) → K) : Finset (I → A) :=
  univ.filter fun z => eval (unit z) p ≠ target z

def patch (p : Poly I A K) (target : (I → A) → K) :=
  ∑ z ∈ mistakes p target, monomial (index z) (target z - eval (unit z) p)

theorem patch_read (p : Poly I A K) (target : (I → A) → K) (z : I → A) :
    eval (unit z) (p + patch p target) = target z := by
  rw [map_add,patch,map_sum]
  simp_rw [read_monomial]
  by_cases h : z ∈ mistakes p target
  · simp [h]
  · have e := not_ne_iff.mp (fun ne => h (mem_filter.mpr ⟨mem_univ _,ne⟩))
    simpa [h] using e

theorem patch_almost {p : Poly I A K} {k : ℕ} (few : Almost k p) (target : (I → A) → K) :
    Almost k (p + patch p target) := by
  intro d hd
  rcases mem_union.mp (support_add hd) with old | new
  · exact few d old
  · unfold patch at new
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp (support_sum new)
    have e : index z = d := by
      by_contra ne
      exact mem_support_iff.mp hz (by simp [coeff_monomial,ne])
    rw [← e]
    have empty : exceptions (index z) = ∅ := by
      ext i
      simp [exceptions,loadAt,exponent]
    simp [empty]

theorem patch_cost {p : Poly I A K} {s e : ℕ} (h : Formula p s) (target : (I → A) → K)
    (few : (mistakes p target).card ≤ e) :
    Formula (p + patch p target) (s + e*(Fintype.card I+1) + 1) := by
  obtain ⟨_,t,c⟩ := h
  obtain ⟨_,u,b⟩ := Formula.sum (s := Fintype.card I) (mistakes p target)
    (fun z => monomial (index z) (target z - eval (unit z) p))
    (fun z _ => ⟨_,Tree.monomial _ _,(degree z).le⟩)
  exact ⟨_,t.add u,Nat.add_le_add_right (Nat.add_le_add c (b.trans (Nat.mul_le_mul_right _ few))) _⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.BlockRead
