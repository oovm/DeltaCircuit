import DeltaCircuitAlgebraicComplexity.ValiantMultiscaleSite
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Project along a finite weighted family of directions. A probe may
choose its slot after seeing the direction. Only second moments of the
individual coordinates enter the estimate. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement
open Mixed

structure Frame (Ω : Type) [Fintype Ω] where
  mass : Ω → ℝ
  coord : Ω → ℕ → ℝ
  positive : ∀ ω, 0 ≤ mass ω
  normalized : ∑ ω, mass ω = 1
  moment : ∀ e, ∑ ω, mass ω * (coord ω e)^2 ≤ 1

namespace Frame

variable {Ω : Type} [Fintype Ω] (P : Frame Ω)

def eval (d : ℕ) (z : ℕ → ℤ) (ω : Ω) : ℝ :=
  ∑ e ∈ Finset.range d, (z e : ℝ) * P.coord ω e

theorem axis_second (d : ℕ) (c : ℕ → ℕ) (i : ℕ) :
    ∑ ω, P.mass ω * (P.eval d (axis c i) ω)^2 ≤ 1 := by
  by_cases h : first c i = 0
  · simp [eval, axis, h]
  have eq (e : ℕ) : first c i = e+1 ↔ first c i - 1 = e := by omega
  have formula (ω : Ω) : P.eval d (axis c i) ω =
      if first c i - 1 ∈ Finset.range d then P.coord ω (first c i - 1) else 0 := by
    simp [eval, axis, eq]
  simp_rw [formula]
  by_cases he : first c i - 1 ∈ Finset.range d
  · simpa only [he, ↓reduceIte] using P.moment (first c i - 1)
  · simp [he]

theorem selection_second (d : ℕ) (c : ℕ → ℕ) (t : Profile ℕ)
    (pick : Ω → ℕ) (mem : ∀ ω, pick ω ∈ t.slots) :
    ∑ ω, P.mass ω * (P.eval d (axis c (pick ω)) ω)^2 ≤ (t.colors c).card := by
  classical
  have rep (j : ℕ) : ∃ i, j ∈ t.colors c → c i = j := by
    by_cases h : j ∈ t.colors c
    · obtain ⟨i, _, eq⟩ := Finset.mem_image.mp h
      exact ⟨i, fun _ => eq⟩
    · exact ⟨0, fun hj => (h hj).elim⟩
  choose r hr using rep
  let term (ω : Ω) (j : ℕ) := P.mass ω * (P.eval d (axis c (r j)) ω)^2
  have each (ω : Ω) :
      P.mass ω * (P.eval d (axis c (pick ω)) ω)^2 ≤ ∑ j ∈ t.colors c, term ω j := by
    have hj : c (pick ω) ∈ t.colors c :=
      Finset.mem_image_of_mem c (List.mem_toFinset.mpr (mem ω))
    have le := Finset.single_le_sum (f := term ω)
      (fun j _ => mul_nonneg (P.positive ω) (sq_nonneg _)) hj
    unfold term at le
    rw [axis_same (hr _ hj)] at le
    exact le
  refine (Finset.sum_le_sum (fun ω _ => each ω)).trans ?_
  rw [Finset.sum_comm]
  simpa using (Finset.sum_le_sum (s := t.colors c) (fun j _ => P.axis_second d c (r j)))

end Frame
end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement
