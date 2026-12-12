import DeltaCircuitInteractive.PCPExpansionSeedCount
import DeltaCircuitInteractive.PCPExpansionCut

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion.Seed

open Finset

abbrev Tuple (P : Type) := Fin 7 → Equiv.Perm P

variable {P : Type} [Fintype P] [DecidableEq P]

def containers (P : Type) [Fintype P] (k : ℕ) :=
  (univ : Finset P).powersetCard k ×ˢ (univ : Finset P).powersetCard (k/4)

def caught (s t : Finset P) : Finset (Tuple P) :=
  Fintype.piFinset fun _ => trapped s (s ∪ t)

def failures (P : Type) [Fintype P] [DecidableEq P] (k : ℕ) :=
  (containers P k).biUnion fun st => caught st.1 st.2

private theorem per_pair {k : ℕ} (small : 2*k ≤ Fintype.card P)
    (st : Finset P × Finset P) (hst : st ∈ containers P k) :
    2^k * (containers P k).card * (caught st.1 st.2).card ≤ Fintype.card (Tuple P) := by
  obtain ⟨s,t⟩ := st
  obtain ⟨hs,ht⟩ := mem_product.mp hst
  obtain rfl := (mem_powersetCard.mp hs).2.symm
  have ht' := (mem_powersetCard.mp ht).2
  dsimp only at ht' small
  have size := card_union_le s t
  have bound := seven_images (show 4*(s ∪ t).card ≤ 5*s.card by omega) small
  let N := (Fintype.card P).choose s.card
  have pos : 0 < N := Nat.choose_pos (by omega)
  have pairs : (containers P s.card).card ≤ N^2 := by
    rw [containers, card_product, card_powersetCard, card_powersetCard, card_univ, sq]
    exact Nat.mul_le_mul_left _ (fewer_sets (Nat.div_le_self _ _) small)
  simp only [caught, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
    Tuple, Fintype.card_fun]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos pos 5)
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ pairs))).trans ?_
  calc
    _ = 2^s.card * (N * (trapped s (s ∪ t)).card)^7 := by ring
    _ = 2^s.card * ((s ∪ t).card.choose s.card)^7 * Fintype.card (Equiv.Perm P)^7 := by
      unfold N
      rw [trapped_ratio, mul_pow, Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ bound

theorem failure_count (P : Type) [Fintype P] [DecidableEq P] (k : ℕ)
    (small : 2*k ≤ Fintype.card P) :
    2^k * (failures P k).card ≤ Fintype.card (Tuple P) := by
  have pos : 0 < (containers P k).card := by
    rw [containers, card_product, card_powersetCard, card_powersetCard, card_univ]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc, Nat.mul_comm (containers P k).card]
  refine (Nat.mul_le_mul_left _ (card_biUnion_le (s := containers P k)
    (t := fun st => caught st.1 st.2))).trans ?_
  rw [mul_sum, ← sum_const_nat (s := containers P k) (f := fun _ => Fintype.card (Tuple P))
    (fun _ _ => rfl)]
  exact sum_le_sum (per_pair small)

private theorem series (B : ℕ → ℕ) (M n : ℕ) (h : ∀ i < n, 2^(i+1) * B i ≤ M) :
    2^n * (∑ i ∈ range n, B i) + M ≤ 2^n * M := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    have last := h n (by omega)
    rw [sum_range_succ, pow_succ]
    rw [pow_succ] at last
    nlinarith only [prev, last]

theorem avoid (P : Type) [Fintype P] [DecidableEq P] :
    ∃ p : Tuple P, ∀ k, 0 < k → 2*k ≤ Fintype.card P → p ∉ failures P k := by
  let n := Fintype.card P / 2
  let M := Fintype.card (Tuple P)
  have pos : 0 < M := Fintype.card_pos
  have h := series (fun i => (failures P (i+1)).card) M n
    (fun i hi => failure_count P (i+1) (by unfold n at hi; omega))
  have lt : ((range n).biUnion fun i => failures P (i+1)).card < (univ : Finset (Tuple P)).card := by
    rw [card_univ]
    refine lt_of_le_of_lt (card_biUnion_le (s := range n) (t := fun i => failures P (i+1))) ?_
    exact lt_of_not_ge fun ge => (not_lt_of_ge (Nat.mul_le_mul_left (2^n) ge))
      ((Nat.lt_add_of_pos_right pos).trans_le h)
  obtain ⟨p, _, hp⟩ := exists_mem_notMem_of_card_lt_card lt
  refine ⟨p, ?_⟩
  rintro (_ | k) hk small hbad
  · omega
  · exact hp (mem_biUnion.mpr ⟨k, mem_range.mpr (by unfold n; omega), hbad⟩)

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion.Seed
