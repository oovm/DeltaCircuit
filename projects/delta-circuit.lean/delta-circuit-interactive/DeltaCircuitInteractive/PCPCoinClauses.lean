import DeltaCircuitInteractive.PCPCoinSoundness
import DeltaCircuitInteractive.PCPClauseGap

namespace DeltaCircuit.Interactive.PCP.Coins

open BLR Hadamard.Alphabet Finset

variable {X A R : Type} {q m : ℕ}

open ThreeCNF

def slotIndex (k : ℕ) : Slot k ≃ Fin (k+2) :=
  (Equiv.sumCongr finTwoEquiv.symm (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_comm 2 k)))

def rowIndex (e : R ≃ Fin m) (k : ℕ) : Row R k ≃ Fin (m * factor k) :=
  (Equiv.prodCongr e ((Equiv.prodCongr (View.code k) (slotIndex k)).trans
    finProdFinEquiv)).trans finProdFinEquiv

def clauses (A : Type) (e : R ≃ Fin m) (b l : ℕ) :
    Strategy (Formula A R) A (Cube (rounds b l * bits m)) (3 * rounds b l) :=
  run (inspect A R) e (rounds b l)

variable (e : R ≃ Fin m) (F : Formula A R)

theorem clauses_perfect (b l : ℕ) (w : A → Bool) (ok : ∀ r, (F r).holds w = true) :
    ∀ s, (clauses A e b l).verifier.accept F s w = true := by
  apply run_perfect
  intro r
  rw [inspect_accept, ok]

theorem clauses_sound [Fintype R] (hm : 0 < m) {b : ℕ} (hb : 0 < b)
    (far : ∀ w, Fintype.card R ≤ b * unsatCount F w) (l : ℕ) (w : A → Bool) :
    2^l * (clauses A e b l).verifier.accepted F w ≤ 2^(rounds b l * bits m) := by
  apply sound _ _ hm _ _ hb
  rw [inspect_rejected]
  exact far w

theorem clauses_cost (b l : ℕ) (s : Cube (rounds b l * bits m)) :
    ((clauses A e b l).plan F s).cost ≤ 3 * rounds b l :=
  run_cost _ _ _ _ _

end DeltaCircuit.Interactive.PCP.Coins
