import DeltaCircuitInteractive.PCPViewVote

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset Cloud

variable {P : Type} {d q t : ℕ}

abbrev Sample (d t : ℕ) := Fin (2*t) × Tape d t

def shifted (s : Fin (t+1)) (j : Fin (2*t)) : Fin (3*t) :=
  ⟨s.val + j.val, by omega⟩

/-- Every shifted interval [s,s+2t) contains the entire voting window. -/
def align (s : Fin (t+1)) : Fin t ↪ Fin (2*t) where
  toFun i := ⟨t+i.val-s.val, by omega⟩
  inj' := by
    intro i j h
    have eq := congrArg Fin.val h
    dsimp at eq
    exact Fin.ext (by omega)

theorem align_eq (s : Fin (t+1)) (i : Fin t) :
    shifted s (align s i) = center i := by
  apply Fin.ext
  change s.val + (t + i.val - s.val) = t + i.val
  omega

def readAt (G : Regular P d q) (r : P → Report d q t)
    (x : P) (s : Fin (t+1)) (p : Sample d t) :=
  opinion G r x (shifted s p.1) p.2

def support (G : Regular P d q) (r : P → Report d q t)
    (x : P) (s : Fin (t+1)) (j : Fin q) :=
  weight (fun p => decide (readAt G r x s p = j))

theorem window_le (G : Regular P d q) (r : P → Report d q t)
    (x : P) (s : Fin (t+1)) (j : Fin q) :
    tally G r x j ≤ support G r x s j := by
  have h := sum_le_sum_of_subset_of_nonneg
    (f := fun l => ∑ w : Tape d t, bit (decide (opinion G r x (shifted s l) w = j)))
    (show univ.map (align s) ⊆ univ from subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [sum_map] at h
  simp only [align_eq] at h
  rw [support, weight, Fintype.sum_prod_type]
  exact h

theorem sample_size (d t : ℕ) : Fintype.card (Sample d t) = 2 * (t * d^(3*t)) := by
  simp [Sample, Tape, Fintype.card_prod, Nat.mul_assoc]

theorem support_lower (G : Regular P d q) {r : P → Report d q t} {a : P → Fin q}
    (win : Decodes G r a) (x : P) (s : Fin (t+1)) :
    Fintype.card (Sample d t) ≤ 2*q * support G r x s (a x) := by
  rw [sample_size, Nat.mul_assoc]
  exact Nat.mul_le_mul_left 2 ((winner_mass G win x).trans
    (Nat.mul_le_mul_left _ (window_le G r x s _)))

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
