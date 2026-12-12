import DeltaCircuitBooleanComplexity.ModPrimeDiagonal
import DeltaCircuitBooleanComplexity.ModAc0Lower

namespace DeltaCircuit.BooleanComplexity.ModPrime

open Finset

variable {p q m : Nat}

theorem weight_vertex (v : Finset (Fin m)) : inputWeight (vertex v) = v.card := by
  simp [inputWeight, vertex, ← sum_filter]

/-- q-1 extra ports suffice for any prescribed shift modulo q. -/
private theorem suffix_exists (hq : 2 ≤ q) (k : Nat) :
    ∃ z : Fin (q-1) → Bool, inputWeight z = k % q := by
  have lt := Nat.mod_lt k (show 0 < q by omega)
  have pos : 0 < (powersetCard (k % q) (univ : Finset (Fin (q-1)))).card := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_pos (by omega)
  obtain ⟨s, hs⟩ := card_pos.mp pos
  exact ⟨vertex s, (weight_vertex s).trans (mem_powersetCard.mp hs).2⟩

noncomputable def probe (hq : 2 ≤ q) (a : Nat) (t v : Finset (Fin m)) :
    Fin (m + (q-1)) → Bool :=
  Fin.append (vertex v)
    (Classical.choose (suffix_exists hq (a + (v ∩ t).card * (q-1))))

theorem probe_left (hq : 2 ≤ q) (a : Nat) (t v : Finset (Fin m)) (i : Fin m) :
    probe hq a t v (Fin.castAdd (q-1) i) = vertex v i := by
  simp [probe]

def readLeft (m l : Nat) (x : Fin (m+l) → Bool) : Finset (Fin m) :=
  univ.filter fun i => x (Fin.castAdd l i) = true

theorem readLeft_probe (hq : 2 ≤ q) (a : Nat) (t v : Finset (Fin m)) :
    readLeft m (q-1) (probe hq a t v) = v := by
  ext i
  simp [readLeft, probe_left, vertex]

theorem weight_append {l : Nat} (x : Fin m → Bool) (y : Fin l → Bool) :
    inputWeight (Fin.append x y) = inputWeight x + inputWeight y := by
  unfold inputWeight
  rw [Fin.sum_univ_add]
  simp

/-- Subtracting the number of marked prefix bits in t makes the modular
response independent of those coordinates, while preserving the prefix. -/
theorem probe_response (p : Nat) (hq : 2 ≤ q) (a : Nat) (t v : Finset (Fin m)) :
    bit p (modGate q (probe hq a t v)) = residueBit p q (a + (v \ t).card) := by
  have val : inputWeight (probe hq a t v) % q = (a + (v \ t).card) % q := by
    unfold probe
    rw [weight_append, weight_vertex, Classical.choose_spec (suffix_exists hq _),
      Nat.add_mod_mod]
    have split : (v \ t).card + (v ∩ t).card = v.card := card_sdiff_add_card_inter _ _
    have prod : (v ∩ t).card * q = (v ∩ t).card * (q-1) + (v ∩ t).card := by
      conv_lhs => rhs; rw [show q = q-1+1 by omega]
      rw [Nat.mul_add, Nat.mul_one]
    rw [show v.card + (a + (v ∩ t).card * (q-1)) =
      a + (v \ t).card + (v ∩ t).card * q by omega, Nat.add_mul_mod_self_right]
  change bit p (decide (q ∣ inputWeight (probe hq a t v))) = _
  simp only [bit, residueBit, decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero, val]

end DeltaCircuit.BooleanComplexity.ModPrime
