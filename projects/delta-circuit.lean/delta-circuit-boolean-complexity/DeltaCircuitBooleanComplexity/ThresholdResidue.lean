import DeltaCircuitBooleanComplexity.ThresholdFormula

namespace DeltaCircuit.BooleanComplexity

open Finset

variable {n w d : Nat} {ι : Type}

/-- Two adjacent threshold tests isolate a single value. -/
theorem Threshold.exact_score (s : Finset ι) (a : ι → Nat) (b : ι → BooleanFn n)
    (two : 2 ≤ w) (width : ∑ i ∈ s, a i ≤ w) (sub : ∀ i ∈ s, Threshold n w d (b i))
    (j : Nat) : Threshold n w (d+2)
      (fun x => decide ((∑ i ∈ s, if b i x then a i else 0) = j)) := by
  let score := fun x => ∑ i ∈ s, if b i x then a i else 0
  have eq : (fun x => decide (score x = j)) = (fun x =>
      decide (j ≤ score x) && (decide (j+1 ≤ score x) != true)) := by
    funext x
    rcases lt_trichotomy (score x) j with h | h | h
    · simp [h.ne, h.not_ge]
    · simp [h]
    · simp [h.ne', Nat.succ_le_of_lt h]
  change Threshold n w (d+2) (fun x => decide (score x = j))
  rw [eq]
  exact (Threshold.replicate s a b width sub j).both
    ((Threshold.replicate s a b width sub (j+1)).sign true) two

/-- Enumerate only feasible scores. Including zero costs one extra port,
and correctly handles a gate with no incoming wires. -/
theorem Threshold.residue (p : Nat) (s : Finset ι) (a : ι → Nat) (b : ι → BooleanFn n)
    (two : 2 ≤ w) (width : ∑ i ∈ s, a i < w) (sub : ∀ i ∈ s, Threshold n w d (b i)) :
    Threshold n w (d+3) (fun x => decide (p ∣ ∑ i ∈ s, if b i x then a i else 0)) := by
  let score := fun x => ∑ i ∈ s, if b i x then a i else 0
  let js := (range w).filter fun j => p ∣ j
  have count : js.card ≤ w := (card_filter_le ..).trans (card_range w).le
  have eq : (fun x => decide (p ∣ score x)) =
      (fun x => decide (∃ j ∈ js, decide (score x = j) = true)) := by
    funext x
    have lt : score x < w := lt_of_le_of_lt (sum_le_sum fun i _ => by
      show (if b i x then a i else 0) ≤ a i
      split <;> simp) width
    simp [js, lt]
  change Threshold n w (d+3) (fun x => decide (p ∣ score x))
  rw [eq]
  exact Threshold.disjunction js (fun j x => decide (score x = j)) count
    (fun j _ => Threshold.exact_score s a b two width.le sub j)

end DeltaCircuit.BooleanComplexity
