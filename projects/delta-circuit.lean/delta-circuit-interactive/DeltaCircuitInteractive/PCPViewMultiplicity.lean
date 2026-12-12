import DeltaCircuitInteractive.PCPViewTrace

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset Cloud

variable {P : Type} {d q t : ℕ}

/-- The unused suffix and the other tape contribute a constant multiplicity. -/
def copies (d t : ℕ) := Fintype.card (Sample d t) * (2*t) * d^(2*t)

theorem suffix_sum {k L : ℕ} (h : k ≤ L) (f : (Fin k → Fin d) → ℕ) :
    ∑ w : Fin L → Fin d, f (takeTape h w) = d^(L-k) * ∑ u, f u := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← Equiv.sum_comp (Fin.appendEquiv k l), Fintype.sum_prod_type, Nat.add_sub_cancel_left]
  have eq (u : Fin k → Fin d) (v : Fin l → Fin d) :
      takeTape h (Fin.appendEquiv k l (u,v)) = u := by
    funext i
    exact Fin.append_left u v i
  simp only [eq, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul,
    ← mul_sum]

theorem copies_size (d t : ℕ) :
    Fintype.card (Pair d t) = copies d t * d^t := by
  rw [Fintype.card_prod, copies, sample_size, show 3*t = 2*t+t by omega, pow_add]
  ring

variable [Fintype P]

theorem trace_sum (G : Regular P d q) (j : Equiv.Perm (Fin d)) (M : P × Fin d → Bool)
    (t : ℕ) (F : ℕ → ℕ) :
    ∑ p : Check P d t, F (traceCount G j M p (t+1)) =
      copies d t * ∑ x, ∑ w, F (visits G M (t+1) x w) := by
  have hk : t ≤ 3*t := by omega
  rw [Fintype.sum_prod_type, mul_sum]
  have inner (x : P) (i : Fin d) :
      (∑ z : Pair d t, F (traceCount G j M ((x,i),z) (t+1))) =
        copies d t * ∑ w : Fin t → Fin d, F (visits G M (t+1) x (front i w)) := by
    rw [Fintype.sum_prod_type]
    simp only [trace_visits G j M _ hk]
    have tail := suffix_sum (d := d) hk (fun w => F (visits G M (t+1) x (front i w)))
    rw [show 3*t-t = 2*t by omega] at tail
    have r : (∑ p : Sample d t, F (visits G M (t+1) x (front i (takeTape hk p.2)))) =
        (2*t) * (d^(2*t) * ∑ w : Fin t → Fin d, F (visits G M (t+1) x (front i w))) := by
      rw [Fintype.sum_prod_type]
      simp only [tail, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [sum_const, card_univ, smul_eq_mul, r, copies]
    ring
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t+1) => Fin d)), Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun i _ => inner x i

theorem trace_square (G : Regular P d q) (j : Equiv.Perm (Fin d)) (M : P × Fin d → Bool)
    (t : ℕ) :
    ∑ p : Check P d t, traceCount G j M p (t+1) ^ 2 = copies d t * squares G M (t+1) :=
  trace_sum G j M t (fun z => z^2)

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
