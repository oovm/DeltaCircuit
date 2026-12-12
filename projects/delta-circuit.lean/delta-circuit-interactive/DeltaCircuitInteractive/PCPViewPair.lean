import DeltaCircuitInteractive.PCPViewPadding

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset Cloud

variable {P : Type} {d q t : ℕ}

abbrev Pair (d t : ℕ) := Sample d t × Sample d t

/-- Look up the left and right labels separately. The offset of each end
within the walk is fixed before the two paddings are sampled. -/
def rejects (G : Regular P d q) (r : P → Report d q t) (b : P × Fin d)
    (s u : Fin (t+1)) (p : Pair d t) : Bool :=
  !G.test b.1 b.2 (readAt G r b.1 s p.1) (readAt G r (G.step b.2 b.1) u p.2)

theorem honest_rejects (G : Regular P d q) (a : P → Fin q) (b : P × Fin d)
    (s u : Fin (t+1)) (p : Pair d t) :
    rejects G (honest G a) b s u p = failed G a b := by
  simp only [rejects, readAt, honest_opinion]
  rfl

private theorem rectangle {X Y : Type} [Fintype X] [Fintype Y] (f : X → Bool) (g : Y → Bool) :
    weight f * weight g = weight (fun p : X × Y => f p.1 && g p.2) := by
  rw [weight, weight, weight, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  cases f x <;> cases g y <;> rfl

theorem pair_lower (G : Regular P d q) {r : P → Report d q t} {a : P → Fin q}
    (win : Decodes G r a) (b : P × Fin d) (s u : Fin (t+1)) :
    bit (failed G a b) * Fintype.card (Pair d t) ≤ 4*q^2 * weight (rejects G r b s u) := by
  cases h : failed G a b with
  | false => simp [bit]
  | true =>
    rw [show bit true = 1 from rfl, one_mul, Fintype.card_prod]
    have lhs := support_lower G win b.1 s
    have rhs := support_lower G win (G.step b.2 b.1) u
    refine (Nat.mul_le_mul lhs rhs).trans ?_
    rw [Nat.mul_mul_mul_comm, show 2*q*(2*q) = 4*q^2 by ring]
    apply Nat.mul_le_mul_left
    rw [support, support, rectangle]
    apply weight_mono
    intro p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [rejects, hp.1, hp.2]
    exact h

variable [Fintype P]

theorem decoded_violations (G : Regular P d q) {r : P → Report d q t} {a : P → Fin q}
    (win : Decodes G r a) (s u : Fin (t+1)) :
    violated G.graph a * Fintype.card (Pair d t) ≤
      4*q^2 * weight (fun p : (P × Fin d) × Pair d t => rejects G r p.1 s u p.2) := by
  have h := sum_le_sum (s := univ) fun b _ => pair_lower G win b s u
  rw [← sum_mul, ← mul_sum] at h
  rw [weight_pair]
  exact h

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
