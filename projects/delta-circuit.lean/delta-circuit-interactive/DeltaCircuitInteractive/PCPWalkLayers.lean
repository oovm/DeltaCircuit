import DeltaCircuitInteractive.PCPWalkNormalize

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk

open Finset Cloud

variable {P : Type} {d e q : ℕ}

variable [Fintype P]

def level (f : P → ℕ) (k : ℕ) (x : P) := decide (k < f x)

def Sparse (f : P → ℕ) := weight (level f 0) ≤ weight (fun x => !level f 0 x)

theorem level_small {f : P → ℕ} (h : Sparse f) (k : ℕ) :
    weight (level f k) ≤ weight (fun x => !level f k x) := by
  refine (weight_mono ?_).trans (h.trans (weight_mono ?_))
  · intro x
    simp only [level, decide_eq_true_eq]
    omega
  · intro x
    simp only [level, Bool.not_eq_true', decide_eq_false_iff_not]
    omega

private theorem levels (a N : ℕ) (ha : a ≤ N) :
    ∑ k ∈ range N, bit (decide (k < a)) = a := by
  have h : (range N).filter (fun k => k < a) = range a := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  simpa only [card_filter, bit, decide_eq_true_eq, card_range] using congrArg card h

private theorem drops (a b N : ℕ) (ha : a ≤ N) :
    ∑ k ∈ range N, bit (decide (k < a) && !decide (k < b)) = a-b := by
  have eq (k : ℕ) : bit (decide (k < a) && !decide (k < b)) + bit (decide (k < min a b)) =
      bit (decide (k < a)) := by
    by_cases x : k < a <;> by_cases y : k < b <;> simp [x, y, lt_min_iff, bit]
  have total := sum_congr (show range N = range N from rfl) (fun k _ => eq k)
  rw [sum_add_distrib, levels _ _ ((min_le_left _ _).trans ha), levels a N ha] at total
  omega

theorem coarea (G : Regular P d q) {c : ℕ} (exp : CutBound G.step c)
    (f : P → ℕ) (h : Sparse f) :
    ∑ x, f x ≤ c * ∑ x, ∑ i, (f x - f (G.step i x)) := by
  let N := ∑ x, f x
  have bound (x : P) : f x ≤ N := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ x)
  have total := sum_le_sum (s := range N) (fun k _ => exp (level f k) (level_small h k))
  rw [← mul_sum] at total
  simp only [weight, level] at total
  conv_lhs at total => rw [sum_comm]; arg 2; ext x; rw [levels _ _ (bound x)]
  conv_rhs at total =>
    rhs
    rw [sum_comm]
    arg 2; ext x
    rw [sum_comm]
    arg 2; ext i
    rw [drops _ _ _ (bound x)]
  exact total

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk
