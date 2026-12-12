import DeltaCircuitInteractive.PCPExpansionImages

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion

open Finset

variable {P : Type} [Fintype P] [DecidableEq P]

abbrev Family (P : Type) := Fin 8 → Equiv.Perm P

def events (s t : Finset P) : Finset (Family P) :=
  Fintype.piFinset fun _ => trapped s (s ∪ t)

def pairs (P : Type) [Fintype P] (k : ℕ) : Finset (Finset P × Finset P) :=
  univ.powersetCard k ×ˢ univ.powersetCard (k/16)

def layer (P : Type) [Fintype P] [DecidableEq P] (k : ℕ) : Finset (Family P) :=
  (pairs P k).biUnion fun st => events st.1 st.2

private theorem eight {N T B M : ℕ} (pos : 0 < N) (h : B^2 ≤ N) (eq : N*T = B*M) :
    N^4 * T^8 ≤ M^8 := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 4) pos)
  calc
    _ = (N*T)^8 := by ring
    _ = (B^2)^4 * M^8 := by rw [eq]; ring
    _ ≤ N^4 * M^8 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)

theorem event_bound (s t : Finset P) (smallS : 2*s.card ≤ Fintype.card P)
    (sizeT : t.card = s.card/16) :
    ((Fintype.card P).choose s.card)^4 * (events s t).card ≤ Fintype.card (Family P) := by
  have size := card_union_le s t
  have h := (few_images (show 16*(s ∪ t).card ≤ 17*s.card by omega)).trans (many_sets smallS)
  simp only [events, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
    Family, Fintype.card_fun]
  exact eight (Nat.choose_pos (by omega)) h (trapped_ratio s (s ∪ t))

theorem layer_bound (P : Type) [Fintype P] [DecidableEq P] (k : ℕ)
    (hk : 2*k ≤ Fintype.card P) :
    4^k * (layer P k).card ≤ Fintype.card (Family P) := by
  let N := (Fintype.card P).choose k
  have pairBound : 4^k * (pairs P k).card ≤ N^4 := by
    rw [pairs, card_product, card_powersetCard, card_powersetCard, card_univ]
    have left : 4^k ≤ N^2 := by
      rw [show 4 = 2^2 by rfl, ← pow_mul, Nat.mul_comm 2 k, pow_mul]
      exact Nat.pow_le_pow_left (many_sets hk) 2
    exact (Nat.mul_le_mul left (Nat.mul_le_mul_left N
      (fewer_sets (Nat.div_le_self k 16) hk))).trans_eq (by unfold N; ring)
  have pos : 0 < (pairs P k).card := by
    rw [pairs, card_product, card_powersetCard, card_powersetCard, card_univ]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc, Nat.mul_comm (pairs P k).card]
  refine (Nat.mul_le_mul pairBound (card_biUnion_le (s := pairs P k)
    (t := fun st => events st.1 st.2))).trans ?_
  rw [mul_sum, ← sum_const_nat (s := pairs P k) (f := fun _ => Fintype.card (Family P))
    (fun _ _ => rfl)]
  refine sum_le_sum fun st hs => ?_
  obtain ⟨h₁,h₂⟩ := mem_product.mp hs
  have sk := (mem_powersetCard.mp h₁).2
  have tk := (mem_powersetCard.mp h₂).2
  unfold N
  rw [← sk]
  exact event_bound _ _ (by omega) (by omega)

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion
