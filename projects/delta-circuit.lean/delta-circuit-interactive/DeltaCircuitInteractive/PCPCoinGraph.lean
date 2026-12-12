import DeltaCircuitInteractive.PCPCoinTapes

namespace DeltaCircuit.Interactive.PCP.Coins

open BLR Hadamard.Alphabet Finset

variable {X A R : Type} {q m : ℕ}

variable {V : Type} (e : R ≃ Fin m)

def graph (V : Type) (e : R ≃ Fin m) (q b l : ℕ) :
    Strategy (Instance V R q) (Address V R q)
      (Cube (rounds (192*b) l * bits (tapeSize m q))) (9 * rounds (192*b) l) :=
  run (reduce V R q) (tapeIndex e q) (rounds (192*b) l)

theorem graph_complete (E : Instance V R q) (sat : Sat E) (b l : ℕ) :
    ∃ w, ∀ s, (graph V e q b l).verifier.accept E s w = true := by
  obtain ⟨w, ok⟩ := Hadamard.Composition.perfect (Hadamard.Alphabet.blocks E) (fits E sat)
  exact ⟨w, run_perfect (reduce V R q) _ _ E w ok⟩

theorem graph_sound [Fintype R] [NeZero q] (hm : 0 < m) {b : ℕ} (hb : 0 < b)
    (E : Instance V R q) (far : Far E 1 b) (l : ℕ) (w : Address V R q → Bool) :
    2^l * (graph V e q b l).verifier.accepted E w ≤
      2^(rounds (192*b) l * bits (tapeSize m q)) := by
  have h := reject E far w
  rw [one_mul] at h
  exact sound (reduce V R q) (tapeIndex e q) (tape_pos hm q) E w
    (Nat.mul_pos (by decide : 0 < 192) hb) h l

theorem graph_budget {C n d : ℕ} (h : m ≤ C * n^d) (q b l : ℕ) :
    rounds (192*b) l * bits (tapeSize m q) ≤
      rounds (192*b) l * (bits C + d * bits n + overhead q) :=
  Nat.mul_le_mul_left _ ((tape_bits m q).trans (Nat.add_le_add_right (bit_budget h) _))

theorem graph_cost (E : Instance V R q) (b l : ℕ)
    (s : Cube (rounds (192*b) l * bits (tapeSize m q))) :
    ((graph V e q b l).plan E s).cost ≤ 9 * rounds (192*b) l :=
  run_cost _ _ _ _ _

end DeltaCircuit.Interactive.PCP.Coins
