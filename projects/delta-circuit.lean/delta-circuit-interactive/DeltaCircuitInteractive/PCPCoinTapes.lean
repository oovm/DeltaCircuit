import DeltaCircuitInteractive.PCPCoinClauses

namespace DeltaCircuit.Interactive.PCP.Coins

open BLR Hadamard.Alphabet Finset

variable {X A R : Type} {q m : ℕ}

def product {S : Type} {n : ℕ} (e : R ≃ Fin m) (f : S ≃ Fin n) :
    R × S ≃ Fin (m*n) := (Equiv.prodCongr e f).trans finProdFinEquiv

def overhead (q : ℕ) := 3 + q + 4*(q*q)

def tapeSize (m q : ℕ) := m * 2^overhead q

private theorem unpack (m q : ℕ) :
    m * ((2 * 2^q) * ((2^2 * (2^(q*q) * 2^(q*q))) * (2^(q*q) * 2^(q*q)))) =
      tapeSize m q := by
  unfold tapeSize overhead
  rw [show 3 + q + 4*(q*q) = (1+q) + ((2+(q*q+q*q))+(q*q+q*q)) by omega]
  simp only [pow_add, pow_one]

/-- The masks, base point and shift are all indexed by their actual
bit vectors. The only supplied numbering is that of the original edges. -/
def tapeIndex (e : R ≃ Fin m) (q : ℕ) : Tapes R q ≃ Fin (tapeSize m q) :=
  let pair := product (View.code (q*q)) (View.code (q*q))
  let localIndex := product (product (View.code 2) pair) pair
  (product e (product (Equiv.refl (Fin (2 * 2^q))) localIndex)).trans (finCongr (unpack m q))

theorem tape_bits (m q : ℕ) : bits (tapeSize m q) ≤ bits m + overhead q := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (enough m)

theorem tape_pos (hm : 0 < m) (q : ℕ) : 0 < tapeSize m q :=
  Nat.mul_pos hm (Nat.pow_pos (by decide))

end DeltaCircuit.Interactive.PCP.Coins
