import DeltaCircuitInteractive.PCPWalkPreparedMixing

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk

open Finset Cloud

variable {P : Type} {d e q : ℕ}

/-- Number of marked checks on a specific port string, with repetitions. -/
def visits (G : Regular P d q) (M : P × Fin d → Bool) :
    (t : ℕ) → P → (Fin t → Fin d) → ℕ
  | 0, _, _ => 0
  | t+1, x, w => bit (M (x, w 0)) + visits G M t (G.step (w 0) x) (fun i => w i.succ)

def localVisits (G : Regular P d q) (M : P × Fin d → Bool) (t : ℕ) (x : P) :=
  ∑ w, visits G M t x w

theorem split_visits (G : Regular P d q) (M : P × Fin d → Bool) (t : ℕ) (x : P)
    (F : ℕ → ℕ) :
    ∑ w, F (visits G M (t+1) x w) =
      ∑ i, ∑ w, F (bit (M (x,i)) + visits G M t (G.step i x) w) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t+1) => Fin d)), Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun w _ => ?_
  simp [Fin.consEquiv, visits]

theorem localVisits_succ (G : Regular P d q) (M : P × Fin d → Bool) (t : ℕ) (x : P) :
    localVisits G M (t+1) x = d^t * outgoing M x + advance G (localVisits G M t) x := by
  have h := split_visits G M t x (fun z => z)
  simpa only [localVisits, outgoing, advance, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, smul_eq_mul, ← mul_sum] using h

/-- Appending one step duplicates every old visit d times and adds the last check. -/
theorem localVisits_last (G : Regular P d q) (M : P × Fin d → Bool) (t : ℕ) (x : P) :
    localVisits G M (t+1) x = d * localVisits G M t x + propagate G (outgoing M) t x := by
  induction t generalizing x with
  | zero =>
    rw [localVisits_succ]
    simp [localVisits, visits, advance, propagate]
  | succ t ih =>
    rw [localVisits_succ]
    have h : advance G (localVisits G M (t+1)) x =
        d * advance G (localVisits G M t) x + advance G (propagate G (outgoing M) t) x := by
      simp only [advance, ih, sum_add_distrib, ← mul_sum]
    rw [h, localVisits_succ, propagate, pow_succ]
    ring

variable [Fintype P]

def totalVisits (G : Regular P d q) (M : P × Fin d → Bool) (t : ℕ) :=
  ∑ x, localVisits G M t x

theorem first_moment (G : Regular P d q) (M : P × Fin d → Bool) (t : ℕ) :
    d * totalVisits G M t = t * d^t * weight M := by
  induction t with
  | zero => simp [totalVisits, localVisits, visits]
  | succ t ih =>
    have h : totalVisits G M (t+1) = d^t * weight M + d * totalVisits G M t := by
      simp only [totalVisits, localVisits_succ, sum_add_distrib, ← mul_sum, outgoing_mass,
        advance_mass]
    rw [h, ih, pow_succ]
    ring

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk
