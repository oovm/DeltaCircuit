import DeltaCircuitBooleanComplexity.ModPrimeMajority

namespace DeltaCircuit.BooleanComplexity

open Finset

/-- Threshold depth at most d with at most w occurrences at each gate.
A sign on an edge is free. A constant depth and polynomial fan-in bound
also bound the size of the unfolded formula by a polynomial. -/
inductive Threshold (n w : Nat) : Nat → BooleanFn n → Prop where
  | input (i : Fin n) : Threshold n w 0 (fun x => x i)
  | pad {d e : Nat} {f : BooleanFn n} (h : Threshold n w d f) (le : d ≤ e) :
      Threshold n w e f
  | sign {d : Nat} {f : BooleanFn n} (h : Threshold n w d f) (b : Bool) :
      Threshold n w d (fun x => f x != b)
  | gate {ι : Type} {d : Nat} (s : Finset ι) (k : Nat) (b : ι → BooleanFn n)
      (width : s.card ≤ w) (sub : ∀ i ∈ s, Threshold n w d (b i)) :
      Threshold n w (d+1) (fun x => decide (k ≤ ∑ i ∈ s, if b i x then 1 else 0))

/-- Nonuniform threshold formulas. Neither the depth nor the polynomial
bounding the number of ports may depend on the input length. -/
def InTC0 (f : ∀ n, BooleanFn n) : Prop :=
  ∃ d a k N : Nat, ∀ n ≥ N, Threshold n (a * n ^ k) d (f n)

variable {n w d : Nat} {ι : Type}

theorem Threshold.disjunction (s : Finset ι) (b : ι → BooleanFn n)
    (width : s.card ≤ w) (sub : ∀ i ∈ s, Threshold n w d (b i)) :
    Threshold n w (d+1) (fun x => decide (∃ i ∈ s, b i x = true)) := by
  have eq : (fun x => decide (∃ i ∈ s, b i x = true)) =
      (fun x => decide (1 ≤ ∑ i ∈ s, (if b i x then 1 else 0 : Nat))) := by
    funext x
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, sum_boole, Nat.cast_id]
    change _ ↔ 0 < _
    simp [Finset.card_pos, Finset.Nonempty]
  rw [eq]
  exact .gate s 1 b width sub

theorem Threshold.both {f g : BooleanFn n} (hf : Threshold n w d f)
    (hg : Threshold n w d g) (width : 2 ≤ w) :
    Threshold n w (d+1) (fun x => f x && g x) := by
  let b : Bool → BooleanFn n := fun i => if i then f else g
  have eq : (fun x => f x && g x) =
      (fun x => decide (2 ≤ ∑ i : Bool, (if b i x then 1 else 0 : Nat))) := by
    funext x
    rw [Fintype.sum_bool]
    cases h : f x <;> cases k : g x <;> simp [b, h, k]
  rw [eq]
  exact .gate univ 2 b (by simpa using width) (by
    intro i _
    cases i
    · exact hg
    · exact hf)

/-- Realize nonnegative integer weights by port repetition. The cost is
the sum of the multiplicities, not just the number of distinct children. -/
theorem Threshold.replicate (s : Finset ι) (a : ι → Nat) (b : ι → BooleanFn n)
    (width : ∑ i ∈ s, a i ≤ w) (sub : ∀ i ∈ s, Threshold n w d (b i)) (k : Nat) :
    Threshold n w (d+1) (fun x => decide (k ≤ ∑ i ∈ s, if b i x then a i else 0)) := by
  let ports := s.sigma (fun i => range (a i))
  have eq : (fun x => decide (k ≤ ∑ i ∈ s, if b i x then a i else 0)) =
      (fun x => decide (k ≤ ∑ j ∈ ports, (if b j.1 x then 1 else 0 : Nat))) := by
    funext x
    unfold ports
    rw [sum_sigma]
    have same (i : ι) : (∑ _ ∈ range (a i), (if b i x then 1 else 0 : Nat)) =
        if b i x then a i else 0 := by cases h : b i x <;> simp
    simp only [same]
  rw [eq]
  exact .gate ports k (fun j => b j.1) (by simpa [ports, card_sigma] using width)
    (fun j hj => sub j.1 (mem_sigma.mp hj).1)

theorem majority_in_tc0 : InTC0 ModPrime.majority := by
  refine ⟨1, 1, 1, 0, fun n _ => ?_⟩
  have h := Threshold.gate (n := n) (w := 1 * n ^ 1) (d := 0)
    (univ : Finset (Fin n)) (n/2 + 1) (fun i x => x i) (by simp) (fun i _ => .input i)
  unfold ModPrime.majority
  simpa only [sum_boole, Nat.cast_id, Nat.succ_le_iff] using h

end DeltaCircuit.BooleanComplexity
