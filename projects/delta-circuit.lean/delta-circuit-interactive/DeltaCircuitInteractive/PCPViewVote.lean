import DeltaCircuitInteractive.PCPViewRoute

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset Cloud

variable {P : Type} {d q t : ℕ}

/-- The decoder samples a length in [t,2t) and a full tape. Only the prefix
of the selected length is read. -/
def center (i : Fin t) : Fin (3*t) := ⟨t+i.val, by omega⟩

def tally (G : Regular P d q) (r : P → Report d q t) (x : P) (a : Fin q) :=
  ∑ i : Fin t, ∑ w : Tape d t, bit (decide (opinion G r x (center i) w = a))

def Decodes (G : Regular P d q) (r : P → Report d q t) (a : P → Fin q) : Prop :=
  ∀ x j, tally G r x j ≤ tally G r x (a x)

theorem decode_exists [NeZero q] (G : Regular P d q) (r : P → Report d q t) :
    ∃ a, Decodes G r a := by
  have one (x : P) : ∃ j, ∀ l, tally G r x l ≤ tally G r x j := by
    obtain ⟨j, _, h⟩ := exists_max_image univ (tally G r x) univ_nonempty
    exact ⟨j, fun l => h l (mem_univ l)⟩
  exact Classical.axiomOfChoice one

theorem tally_total (G : Regular P d q) (r : P → Report d q t) (x : P) :
    ∑ a, tally G r x a = t * d^(3*t) := by
  unfold tally
  rw [sum_comm]
  have h (i : Fin t) : (∑ a : Fin q, ∑ w : Tape d t,
      bit (decide (opinion G r x (center i) w = a))) = d^(3*t) := by
    rw [sum_comm]
    simp [bit, Tape]
  simp only [h, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

theorem winner_mass (G : Regular P d q) {r : P → Report d q t} {a : P → Fin q}
    (win : Decodes G r a) (x : P) :
    t * d^(3*t) ≤ q * tally G r x (a x) := by
  have h := sum_le_sum (s := univ) fun j _ => win x j
  simpa only [tally_total, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using h

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
