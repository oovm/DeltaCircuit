import DeltaCircuitInteractive.PCPWalkCorrelation

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk

open Finset Cloud

variable {P : Type} {d e q : ℕ}

/-- A path retains the port of each step, including self-loops and parallel edges. -/
def endpoint (G : Regular P d q) : (t : ℕ) → (Fin t → Fin d) → P → P
  | 0, _, x => x
  | t+1, w, x => endpoint G t (fun i => w i.succ) (G.step (w 0) x)

theorem count_paths (G : Regular P d q) (f : P → ℕ) (t : ℕ) (x : P) :
    propagate G f t x = ∑ w : Fin t → Fin d, f (endpoint G t w x) := by
  induction t generalizing x with
  | zero => simp [propagate, endpoint]
  | succ t ih =>
    rw [propagate, advance, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t+1) => Fin d)),
      Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [ih]
    refine sum_congr rfl fun w _ => ?_
    simp [Fin.consEquiv, endpoint]

variable [Fintype P]

def between (G : Regular P d q) (S T : P → Bool) (t : ℕ) :=
  weight (fun p : P × (Fin t → Fin d) => S p.1 && T (endpoint G t p.2 p.1))

theorem between_eq (G : Regular P d q) (S T : P → Bool) (t : ℕ) :
    between G S T t = ∑ x, bit (S x) * propagate G (fun y => bit (T y)) t x := by
  rw [between, weight, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [count_paths, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  cases S x <;> simp [bit]

theorem indicator_variance (S : P → Bool) :
    variance (fun x => bit (S x)) = weight S * (Fintype.card P - weight S) := by
  have h (x : P) : bit (S x)^2 = bit (S x) := by cases S x <;> rfl
  simp only [variance, h, weight, Nat.mul_sub, sq, Nat.mul_comm (Fintype.card P)]

theorem mixing_sets (G : Regular P d q) {k c : ℕ} (hd : 0 < d) (hc : 0 < c)
    (half : k+k = d) (hold : Holds G k) (exp : CutBound G.step c) (S T : P → Bool) (t : ℕ) :
    scale d c ^ t * sqGap (Fintype.card P * between G S T t) (weight S * (d^t * weight T)) ≤
      (scale d c - 1)^t * (d^t)^2 * (weight S * (Fintype.card P - weight S)) *
        (weight T * (Fintype.card P - weight T)) := by
  rw [between_eq, ← indicator_variance, ← indicator_variance]
  exact mixing_correlation G hd hc half hold exp (fun x => bit (S x)) (fun y => bit (T y)) t

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk
