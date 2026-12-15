import DeltaCircuitAlgebraicComplexity.ValiantSweepCrossing
import DeltaCircuitAlgebraicComplexity.ValiantSweepBoxDirections
import DeltaCircuitAlgebraicComplexity.ValiantSpliceCriterion
import DeltaCircuitAlgebraicComplexity.ValiantBalancedPrice

/-! Coalesce all profiles with the same physical cut before measuring the entire sum. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Matrix
open scoped Classical

open Finset Live

variable {K Q J : Type} [Field K] {d m p w t : ℕ}

/-- The root has fixed color. Only the other d colors need to be recorded. -/
def routeWord (d : ℕ) (c : Side) : Fin d → Bool := fun i => c (i.val+1)

def routeSide (v : Fin d → Bool) : Side
  | 0 => true
  | i+1 => if h : i < d then v ⟨i,h⟩ else true

theorem route_agree {c : Side} (root : c 0 = true) (i : ℕ) (hi : i ≤ d) :
    routeSide (routeWord d c) i = c i := by
  cases i with
  | zero => exact root.symm
  | succ j => simp [routeSide,routeWord,show j < d by omega]

theorem route_boundary {c : Side} (root : c 0 = true) (d : ℕ) :
    boundary (routeSide (routeWord d c)) d = boundary c d := by
  apply Finset.filter_congr
  intro i hi
  have lt := mem_range.mp hi
  rw [route_agree root _ lt.le,route_agree root _ lt]

theorem route_read {c : Side} (root : c 0 = true) (x y : Ports Q d) :
    join (routeSide (routeWord d c)) x y = join c x y := by
  apply Prod.ext <;> funext i
  · simp only [join,route_agree root _ i.isLt.le]
  · simp only [join,route_agree root _ i.isLt]

abbrev Directions (d m : ℕ) :=
  {v : Fin d → Bool // m ≤ (boundary (routeSide v) d).card}

theorem direction_count (d m : ℕ) : Fintype.card (Directions d m) ≤ 2^d := by
  have n := Fintype.card_le_of_injective (Subtype.val : Directions d m → Fin d → Bool)
    Subtype.val_injective
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using n

/-- Group by physical cuts, with exactly the same total budget and
no assumptions on the values at unmatched addresses. -/
theorem pack_directions [Fintype J] (g : J → Ports Q d → K) (r : J → ℕ)
    (c : J → Side) (root : ∀ i, c i 0 = true)
    (wide : ∀ i, m ≤ (boundary (c i) d).card)
    (low : ∀ i, Separated (cutTable (c i) (g i)) (r i)) :
    ∃ (F : Directions d m → Ports Q d → K) (R : Directions d m → ℕ),
      (∀ z, ∑ v, F v z = ∑ i, g i z) ∧ (∑ v, R v) = ∑ i, r i ∧
      ∀ v, Separated (cutTable (routeSide v.val) (F v)) (R v) := by
  let f (i : J) : Directions d m :=
    ⟨routeWord d (c i), by rw [route_boundary (root i)]; exact wide i⟩
  let F := fun (v : Directions d m) (z : Ports Q d) => ∑ i with f i = v, g i z
  let R := fun v => ∑ i with f i = v, r i
  refine ⟨F,R,fun z => sum_fiberwise_of_maps_to (fun i _ => mem_univ (f i)) (fun i => g i z),
    sum_fiberwise_of_maps_to (fun i _ => mem_univ (f i)) r,?_⟩
  intro v
  apply separated_batch (F := fun i => cutTable (routeSide v.val) (g i)) (r := r)
  intro i hi
  rw [← (mem_filter.mp hi).2]
  have e : cutTable (routeSide (routeWord d (c i))) (g i) = cutTable (c i) (g i) := by
    funext x y
    exact congrArg (g i) (route_read (root i) x y)
  change Separated (cutTable (routeSide (routeWord d (c i))) (g i)) (r i)
  rw [e]
  exact low i

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
