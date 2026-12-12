import DeltaCircuitAlgebraicComplexity.ValiantSubtreeGap
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! The charge at each node can take its own supremum over frames and
direction-dependent endpoints. The placement is fixed for the tree. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement
open Mixed

def tests (d : ℕ) (z : ℕ → ℕ → ℤ) (t : Profile ℕ) : Set ℝ :=
  {a | a = 0 ∨ ∃ (Ω : Type) (_ : Fintype Ω) (P : Frame Ω) (x y : Ω → ℕ),
    (∀ ω, x ω ∈ t.slots) ∧ (∀ ω, y ω ∈ t.slots) ∧ a = P.gap d z x y}

def extent (d : ℕ) (z : ℕ → ℕ → ℤ) (t : Profile ℕ) : ℝ :=
  sSup (tests d z t)

variable {s t : Profile ℕ}

theorem tests_le (d n : ℕ) (h : Profile.Below t s) (nd : s.slots.Nodup)
    {a : ℝ} (ha : a ∈ tests d (site s n) t) : a ≤ 16 * t.leaves := by
  rcases ha with rfl | ⟨Ω, inst, P, x, y, hx, hy, rfl⟩
  · positivity
  · exact P.subtree_gap d n h nd x y hx hy

theorem extent_le (d n : ℕ) (h : Profile.Below t s) (nd : s.slots.Nodup) :
    extent d (site s n) t ≤ 16 * t.leaves :=
  csSup_le ⟨0, Or.inl rfl⟩ (fun _ ha => tests_le d n h nd ha)

theorem gap_le_extent (d n : ℕ) (h : Profile.Below t s) (nd : s.slots.Nodup)
    {Ω : Type} [Fintype Ω] (P : Frame Ω) (x y : Ω → ℕ)
    (hx : ∀ ω, x ω ∈ t.slots) (hy : ∀ ω, y ω ∈ t.slots) :
    P.gap d (site s n) x y ≤ extent d (site s n) t := by
  apply le_csSup (s := tests d (site s n) t)
  · exact ⟨16 * t.leaves, fun _ ha => tests_le d n h nd ha⟩
  · exact Or.inr ⟨Ω, inferInstance, P, x, y, hx, hy, rfl⟩

def charge (d : ℕ) (z : ℕ → ℕ → ℤ) : Profile ℕ → ℝ
  | .tip _ => 0
  | .node j l r =>
    j * extent d z (.node j l r) + charge d z l + charge d z r

private theorem descend {a b c : Profile ℕ} (ab : Profile.Below a b)
    (bc : Profile.Below b c) : Profile.Below a c := by
  induction bc with
  | here => exact ab
  | left j r _ ih => exact .left j r ih
  | right j l _ ih => exact .right j l ih

theorem charge_le_total (d n : ℕ) (h : Profile.Below t s) (nd : s.slots.Nodup) :
    charge d (site s n) t ≤ 16 * t.total := by
  induction t with
  | tip => simp [charge, Profile.total]
  | node j l r il ir =>
    have top := mul_le_mul_of_nonneg_left (extent_le d n h nd) (Nat.cast_nonneg (α := ℝ) j)
    have left := il (descend (.left j r .here) h)
    have right := ir (descend (.right j l .here) h)
    rw [charge, Profile.total]
    refine (add_le_add (add_le_add top left) right).trans ?_
    rw [Profile.leaves]
    push_cast
    exact le_of_eq (by ring)

theorem charge_le (d n : ℕ) (s : Profile ℕ) (nd : s.slots.Nodup) :
    charge d (site s n) s ≤ 16 * s.longest * s.leaves := by
  refine (charge_le_total d n .here nd).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast s.amortized) (by norm_num)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement
