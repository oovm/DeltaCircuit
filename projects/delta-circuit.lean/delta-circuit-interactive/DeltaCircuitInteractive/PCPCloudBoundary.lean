import DeltaCircuitInteractive.PCPCloudPlurality

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud

open Finset

variable {V R : Type} {d q : ℕ} [Fintype R] {E : Instance V R q}

def boundary (W : Wiring E d) (S : Port R → Bool) :=
  ∑ x, ∑ i, bit (S x && !S (W.route i x))

theorem changed_eq (E : Instance V R q) (f : Port R → Fin q) (g : V → Fin q) :
    changed E f g = ∑ j, weight (minority E f g j) := by
  unfold changed weight
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (f x) (mem_univ _)]
  · simp [minority]
  · intro j _ ne
    simp [minority, Ne.symm ne, bit]

omit [Fintype R] in
private theorem crosses (W : Wiring E d) (f : Port R → Fin q) (g : V → Fin q)
    (x : Port R) (i : Fin d) :
    ∑ j, bit (minority E f g j x && !minority E f g j (W.route i x)) ≤
      bit (!(f x == f (W.route i x))) := by
  rw [sum_eq_single_of_mem (f x) (mem_univ _)]
  · by_cases h : f (W.route i x) = f x
    · simp [minority, W.same, h, bit]
    · simp [minority, h, Ne.symm h, bit]
      split <;> omega
  · intro j _ ne
    simp [minority, Ne.symm ne, bit]

/-- At its tail a directed check has only one possible minority label. -/
theorem boundary_le (W : Wiring E d) (f : Port R → Fin q) (g : V → Fin q) :
    ∑ j, boundary W (minority E f g j) ≤ conflicts W f := by
  unfold boundary conflicts
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun i _ => crosses W f g x i

def Expands [DecidableEq V] (W : Wiring E d) (c : ℕ) : Prop :=
  ∀ S, small E S → weight S ≤ c * boundary W S

theorem changed_le [DecidableEq V] {W : Wiring E d} {c : ℕ} (exp : Expands W c)
    {f : Port R → Fin q} {g : V → Fin q} (win : Plurality E f g) :
    changed E f g ≤ c * conflicts W f := by
  rw [changed_eq]
  refine le_trans ?_ (Nat.mul_le_mul_left c (boundary_le W f g))
  rw [mul_sum]
  exact sum_le_sum fun j _ => exp _ (minority_small win j)

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud
