import DeltaCircuitInteractive.PCPViewCharge

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset Cloud

variable {P : Type} {d q t : ℕ}

private theorem restricted_square {X : Type} [Fintype X] (b : X → Bool) (z : X → ℕ) :
    (∑ x, bit (b x) * z x)^2 ≤ weight b * ∑ x, z x ^ 2 := by
  let s := univ.filter (fun x => b x = true)
  have size : weight b = s.card := by simp only [s, weight, card_filter, bit]
  have part : ∑ x, bit (b x) * z x = ∑ x ∈ s, z x := by
    simp only [s, sum_filter, bit, ite_mul, one_mul, zero_mul]
  have h := variance_add (fun x : ↥s => z x)
  have h1 : ∑ x : ↥s, z x = ∑ x ∈ s, z x := by
    rw [← attach_eq_univ, sum_attach]
  have h2 : ∑ x : ↥s, z x ^ 2 = ∑ x ∈ s, z x ^ 2 := by
    rw [← attach_eq_univ, sum_attach s (fun x => z x ^ 2)]
  rw [Fintype.card_coe, h1, h2] at h
  rw [size, part]
  exact ((Nat.le_add_left _ _).trans_eq h).trans (Nat.mul_le_mul_left _
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => Nat.zero_le _)))

variable [Fintype P]

theorem charged_square (G : Regular P d q) (j : Equiv.Perm (Fin d))
    (a : P → Fin q) (label : P → Fin (AlphabetSize d q t)) :
    (∑ p, charged G j a label p)^2 ≤
      violated (power G j t) label * (copies d t * squares G (failed G a) (t+1)) := by
  have h := restricted_square (loses G j label)
    (fun p => traceCount G j (failed G a) p (t+1))
  rw [trace_square] at h
  exact h

private theorem cancel_counts {n d z m S K C H Q D : ℕ} (hd : 0 < d)
    (lo : m * (S*z) ≤ K*C) (up : C^2 ≤ H * (S*Q))
    (moment : n*d^2*Q ≤ m*(z*d)*D) :
    n*d*(S*z)*m ≤ K^2*H*D := by
  have base : n*d*Q ≤ m*z*D := by
    apply Nat.le_of_mul_le_mul_left _ hd
    nlinarith only [moment]
  rcases Nat.eq_zero_or_pos (m * (S*z)) with zero | pos
  · rw [Nat.mul_comm _ m, ← Nat.mul_assoc, Nat.mul_comm m, Nat.mul_assoc, zero, Nat.mul_zero]
    exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_left _ pos
  nlinarith only [Nat.mul_le_mul_left (n*d) (Nat.pow_le_pow_left lo 2),
    Nat.mul_le_mul_left (n*d*K^2) up, Nat.mul_le_mul_left (K^2*H*S) base]

/-- Weighted rejection bound, before any assumption on the source gap. -/
theorem power_rejection (G : Regular P d q) {j : Equiv.Perm (Fin d)} (rev : Reversible G j)
    {k c : ℕ} (hd : 0 < d) (hc : 0 < c) (half : k+k = d) (hold : Holds G k)
    (exp : CutBound G.step c) {r : P → Report d q t} {a : P → Fin q} (win : Decodes G r a) :
    let label := fun x => Fintype.equivFin (Report d q t) (r x)
    let m := (t+1) * violated G.graph a
    Fintype.card (Check P d t) * m ≤
      (4*q^2)^2 * violated (power G j t) label * ((1+4*scale d c)*(Fintype.card P*d)+m) := by
  have lo := charged_lower G j rev win
  rw [copies_size] at lo
  have mom := second_moment G hd hc half hold exp (failed G a) (t+1)
  dsimp only at mom
  rw [failed_weight, pow_succ d t, mul_right_comm (t+1) (d^t*d) (violated G.graph a)] at mom
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, copies_size]
  exact cancel_counts hd lo (charged_square G j a _) mom

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
