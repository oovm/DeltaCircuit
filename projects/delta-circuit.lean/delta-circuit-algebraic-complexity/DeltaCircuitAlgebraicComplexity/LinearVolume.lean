import DeltaCircuit.BudgetWitness
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace DeltaCircuit.AlgebraicComplexity.LinearVolume

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Each wire records its responses to the coordinate perturbations.
Old wires remain available for arbitrary reuse. -/
abbrev Pool (ι : Type) := Set (ι → ℂ)

def inputs (ι : Type) [DecidableEq ι] : Pool ι :=
  Set.range (fun i => (1 : Matrix ι ι ℂ) i)

inductive Step : Pool ι → Nat → Pool ι → Prop where
  | combine {S : Pool ι} {u v : ι → ℂ} {a b : ℂ} (hu : u ∈ S) (hv : v ∈ S)
      (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
      Step S 1 (insert (a • u + b • v) S)

/-- Bound all full-size minors at once, including selections with repeats. -/
def Bounded (S : Pool ι) (r : ℝ) : Prop :=
  ∀ M : Matrix ι ι ℂ, (∀ i, M i ∈ S) → ‖M.det‖ ≤ r

theorem permuted_identity (e : Equiv.Perm ι) :
    ‖((1 : Matrix ι ι ℂ).submatrix e id).det‖ = 1 := by
  rw [det_permute, det_one, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [h]

theorem inputs_bounded : Bounded (inputs ι) 1 := by
  intro M rows
  choose f hf using rows
  by_cases inj : Function.Injective f
  · let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, rfl⟩)
    have eq : M = (1 : Matrix ι ι ℂ).submatrix e id := by
      ext i j
      exact congrFun (hf i).symm j
    rw [eq, permuted_identity]
  · obtain ⟨i, j, eq, ne⟩ := Function.not_injective_iff.mp inj
    rw [det_zero_of_row_eq ne (by rw [← hf i, ← hf j, eq]), norm_zero]
    exact zero_le_one

theorem Bounded.combine {S : Pool ι} {r : ℝ} {u v : ι → ℂ} {a b : ℂ}
    (bound : Bounded S r) (pos : 0 ≤ r) (hu : u ∈ S) (hv : v ∈ S)
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    Bounded (insert (a • u + b • v) S) (r+r) := by
  intro M rows
  by_cases old : ∀ i, M i ∈ S
  · exact (bound M old).trans (le_add_of_nonneg_right pos)
  obtain ⟨i, hi⟩ := not_forall.mp old
  have fresh := (Set.mem_insert_iff.mp (rows i)).resolve_right hi
  by_cases zero : M.det = 0
  · rw [zero, norm_zero]
    exact add_nonneg pos pos
  have replace (z : ι → ℂ) (hz : z ∈ S) : ‖(M.updateRow i z).det‖ ≤ r := by
    apply bound
    intro j
    by_cases eq : j = i
    · subst j; rwa [updateRow_self]
    · rw [updateRow_ne eq]
      exact (Set.mem_insert_iff.mp (rows j)).resolve_left
        (fun h => zero (det_zero_of_row_eq eq (h.trans fresh.symm)))
  have expand : M.det = a * (M.updateRow i u).det + b * (M.updateRow i v).det := by
    rw [← det_updateRow_smul, ← det_updateRow_smul, ← det_updateRow_add,
      ← fresh, updateRow_eq_self]
  rw [expand]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_mul ha (replace u hu) (norm_nonneg _) zero_le_one).trans (one_mul r).le
  · rw [norm_mul]
    exact (mul_le_mul hb (replace v hv) (norm_nonneg _) zero_le_one).trans (one_mul r).le

theorem run_bound {S : Pool ι} {s : Nat} (run : Budget.Run Step (inputs ι) S s) :
    Bounded S (2 ^ s) := by
  induction run with
  | initial => rw [pow_zero]; exact inputs_bounded
  | @extend S T n k _ step ih =>
    cases step with
    | combine hu hv ha hb =>
      rw [pow_succ, mul_two]
      exact ih.combine (pow_nonneg (by norm_num) _) hu hv ha hb

end DeltaCircuit.AlgebraicComplexity.LinearVolume
