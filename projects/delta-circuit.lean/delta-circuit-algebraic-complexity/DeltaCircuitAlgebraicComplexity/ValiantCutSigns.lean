import DeltaCircuitAlgebraicComplexity.ValiantEdgeProbe
import Mathlib.Tactic.Ring

/-! Signs for simultaneous edge tests. Maximize the squared norm of a
signed sum of cut vectors. Flipping any one cut cannot improve it. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.EdgeProbe
open Finset
open scoped Classical

abbrev Cut := ℕ → Bool

def step (c : Cut) (i : ℕ) : ℤ :=
  (if c i then 1 else 0) - (if c (i+1) then 1 else 0)

def dot (d : ℕ) (c g : Cut) := ∑ i ∈ range d, step c i * step g i

theorem diagonal (d : ℕ) (c : Cut) : dot d c c = (boundary c d).card := by
  unfold dot boundary
  rw [← sum_boole]
  apply sum_congr rfl
  intro i _
  cases h : c i <;> cases k : c (i+1) <;> simp [step,h,k]

theorem loss_dot (d : ℕ) (c g : Cut) :
    (loss (boundary c d) c g : ℤ) + dot d c g = (boundary c d).card := by
  unfold loss rowLeaks colLeaks dot boundary
  rw [Nat.cast_add,← sum_boole,← sum_boole,← sum_boole, sum_filter, sum_filter,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases h : c i <;> cases k : c (i+1) <;> cases u : g i <;> cases v : g (i+1) <;>
    simp [step,h,k,u,v]

def turn (c : Cut) (s : Bool) : Cut := fun i => if s then !(c i) else c i

theorem turn_boundary (c : Cut) (s : Bool) (d : ℕ) :
    boundary (turn c s) d = boundary c d := by
  cases s <;> simp [turn,boundary]

theorem turn_step (c : Cut) (s : Bool) (i : ℕ) :
    step (turn c (!s)) i = -step (turn c s) i := by
  cases s <;> cases h : c i <;> cases k : c (i+1) <;> simp [step,turn,h,k]

variable {R : Type} [Fintype R]

def total (f : R → Cut) (i : ℕ) := ∑ j, step (f j) i

def energy (d : ℕ) (f : R → Cut) := ∑ i ∈ range d, (total f i)^2

theorem flip (d : ℕ) (f : R → Cut) (s : R → Bool) (j : R) :
    let g := fun k => turn (f k) (s k)
    let h := fun k => turn (f k) ((Function.update s j (!(s j))) k)
    energy d h - energy d g =
      4 * (dot d (g j) (g j) - ∑ k, dot d (g k) (g j)) := by
  intro g h
  have diff (i : ℕ) : total h i = total g i - 2 * step (g j) i := by
    have eq : ∀ k, step (h k) i = step (g k) i - if k = j then 2 * step (g j) i else 0 := by
      intro k
      by_cases hk : k = j
      · subst k
        simp only [h,g,Function.update_self,turn_step,ite_true]
        ring
      · simp [h,g,hk]
    unfold total
    simp only [eq,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  unfold energy dot
  rw [← sum_sub_distrib, sum_comm (s := (univ : Finset R)) (t := range d),
    ← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [diff,← sum_mul]
  unfold total
  ring

/-- Every cut saves at least its own number of crossed edges, simultaneously. -/
theorem signs (d : ℕ) (f : R → Cut) :
    ∃ s : R → Bool, let g := fun k => turn (f k) (s k)
                    ∀ j, (∑ k, loss (boundary (g k) d) (g k) (g j)) +
                      (boundary (f j) d).card ≤ ∑ k, (boundary (g k) d).card := by
  obtain ⟨s,_,best⟩ := exists_max_image (univ : Finset (R → Bool))
    (fun s => energy d (fun k => turn (f k) (s k))) univ_nonempty
  refine ⟨s,?_⟩
  intro g j
  have better := best (Function.update s j (!(s j))) (mem_univ _)
  have change := flip d f s j
  dsimp only at change better
  have score : ((boundary (f j) d).card : ℤ) ≤ ∑ k, dot d (g k) (g j) := by
    rw [diagonal,turn_boundary] at change
    unfold g
    omega
  have balance := sum_congr (s₁ := (univ : Finset R)) rfl
    (fun k _ => loss_dot d (g k) (g j))
  rw [sum_add_distrib,← Nat.cast_sum,← Nat.cast_sum] at balance
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.EdgeProbe
