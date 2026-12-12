import DeltaCircuitInteractive.PCPViewRejection

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset Cloud

variable {P : Type} {d q t : ℕ}

/-- Convert a bound in terms of the decoder's actual loss into a uniform
gap. The auxiliary numerator is capped before cancellation. -/
private theorem uniform_gap {N M H K B a b m : ℕ} (pos : 0 < N)
    (lower : a*N ≤ b*m) (bound : M*m ≤ K*H*(B*N+m)) :
    min a b * M ≤ b * (K * (B+1)) * H := by
  have low : min a b * N ≤ b*m :=
    (Nat.mul_le_mul_right _ (min_le_left _ _)).trans lower
  rcases le_total m N with small | large
  · apply Nat.le_of_mul_le_mul_left _ pos
    nlinarith only [Nat.mul_le_mul_left M low, Nat.mul_le_mul_left b bound,
      Nat.mul_le_mul_left (b*K*H) small]
  · apply Nat.le_of_mul_le_mul_left _ (pos.trans_le large)
    nlinarith only [Nat.mul_le_mul_right (m*M) (min_le_right a b),
      Nat.mul_le_mul_left b bound, Nat.mul_le_mul_left (b*K*H*B) large]

def loss (q d c : ℕ) := (4*q^2)^2 * (2 + 4 * scale d c)

theorem power_far [Fintype P] [NeZero q] (G : Regular P d q) {j : Equiv.Perm (Fin d)}
    (rev : Reversible G j) {k c : ℕ} (hd : 0 < d) (hc : 0 < c) (half : k+k = d)
    (hold : Holds G k) (exp : CutBound G.step c) {u v : ℕ}
    (far : Far G.graph u v) (t : ℕ) :
    Far (power G j t) (min ((t+1)*u) v) (v * loss q d c) := by
  intro label
  rcases Nat.eq_zero_or_pos (Fintype.card P) with empty | pos
  · simp [empty]
  let r := fun x => (Fintype.equivFin (Report d q t)).symm (label x)
  obtain ⟨a, win⟩ := decode_exists G r
  have h := power_rejection G rev hd hc half hold exp win
  simp only [r, Equiv.apply_symm_apply] at h
  have base := far a
  rw [Fintype.card_prod, Fintype.card_fin] at base
  have lower : (t+1)*u * (Fintype.card P*d) ≤ v * ((t+1) * violated G.graph a) := by
    nlinarith only [Nat.mul_le_mul_left (t+1) base]
  unfold loss
  rw [show 2 + 4 * scale d c = 1 + 4 * scale d c + 1 by omega]
  exact uniform_gap (Nat.mul_pos pos hd) lower h

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
