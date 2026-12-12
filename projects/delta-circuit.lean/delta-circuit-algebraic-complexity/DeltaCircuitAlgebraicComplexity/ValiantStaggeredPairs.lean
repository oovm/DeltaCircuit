import DeltaCircuitAlgebraicComplexity.ValiantChainCut

/-! Two staggered matchings test the strength of the cut inequalities.
A pair broadcasts 2w bits. All other joins carry zero-bit addresses. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Matching
open Mixed Profile

def pair (w i : ℕ) : Profile ℕ := .node (2*w) (.tip i) (.tip (i+1))

def lastPair (w : ℕ) : ℕ → Profile ℕ
  | 0 => .tip 0
  | 1 => pair w 0
  | d+2 => .node 0 (lastPair w d) (pair w (d+1))

def lastFree (w : ℕ) : ℕ → Profile ℕ
  | 0 => .tip 0
  | d+1 => .node 0 (lastPair w d) (.tip (d+1))

private theorem basic (w d : ℕ) :
    (lastPair w d).slots = List.range (d+1) ∧
    (lastPair w d).leaves = d+1 ∧ (lastPair w d).longest ≤ d+2*w := by
  induction d using Nat.twoStepInduction with
  | zero => simp [lastPair, slots, leaves, longest]
  | one => simp [lastPair, pair, slots, leaves, longest, List.range_succ, Nat.add_comm]
  | more d ih _ =>
    obtain ⟨s, l, h⟩ := ih
    rw [lastPair, slots, s, leaves, l, longest]
    simp only [pair, slots, leaves, longest, List.singleton_append]
    rw [List.range_succ (n := d+2), List.range_succ (n := d+1), List.append_assoc]
    exact ⟨rfl, trivial, by omega⟩

theorem admissible (w d : ℕ) :
    AdmissibleGroup (List.range (d+1)) (d+2*w) (lastPair w d) ∧
    AdmissibleGroup (List.range (d+1)) (d+2*w) (lastFree w d) := by
  have mk (s : Profile ℕ) (ord : s.slots = List.range (d+1))
      (len : s.leaves = d+1) (dep : s.longest ≤ d+2*w) :
      AdmissibleGroup (List.range (d+1)) (d+2*w) s :=
    ⟨ord ▸ List.Perm.refl _, dep,
      s.amortized.trans (Nat.mul_le_mul dep (by simp [len]))⟩
  obtain ⟨s, l, h⟩ := basic w d
  refine ⟨mk _ s l h, ?_⟩
  cases d with
  | zero => exact mk _ s l h
  | succ d =>
    obtain ⟨s', l', h'⟩ := basic w d
    apply mk
    · rw [lastFree, slots, s', slots, List.range_succ (n := d+1)]
    · rw [lastFree, leaves, l', leaves]
    · rw [lastFree, longest, longest]
      omega

theorem free_join (c : ℕ → Bool) (l r : Profile ℕ) :
    crossBits c (.node 0 l r) = crossBits c l + crossBits c r := by
  have zero (t : Profile ℕ) (h : Mono c t) : crossBits c t = 0 := by
    cases t with
    | tip => rfl
    | node => rw [crossBits, ite_eq_left h]
  rw [crossBits]
  split
  · rename_i h
    obtain ⟨b,hb⟩ := h
    rw [zero l ⟨b, fun i hi => hb i (by simp [slots, hi])⟩,
      zero r ⟨b, fun i hi => hb i (by simp [slots, hi])⟩]
  · exact Nat.zero_add _

theorem pair_bits (c : ℕ → Bool) (w i : ℕ) :
    crossBits c (pair w i) = if c i = c (i+1) then 0 else 2*w := by
  have eq : Mono c (pair w i) ↔ c i = c (i+1) := by
    constructor
    · rintro ⟨b, hb⟩
      exact (hb i (by simp [pair, slots])).trans (hb (i+1) (by simp [pair, slots])).symm
    · intro h
      exact ⟨c (i+1), by simp [pair, slots, h]⟩
  unfold pair at *
  rw [crossBits]
  simp only [eq, crossBits, Nat.add_zero]

theorem count (c : ℕ → Bool) (w d : ℕ) :
    crossBits c (lastPair w d) + crossBits c (lastFree w d) =
      2*w*(boundary c d).card := by
  induction d with
  | zero => simp [lastPair, lastFree, crossBits, boundary]
  | succ d ih =>
    have extra : crossBits c (lastPair w (d+1)) =
        crossBits c (lastFree w d) + crossBits c (pair w d) := by
      cases d with
      | zero => simp [lastPair, lastFree, crossBits]
      | succ d => simp only [lastPair, lastFree, free_join, crossBits, Nat.add_zero]
    rw [extra, lastFree, free_join, crossBits, pair_bits]
    have fresh : d ∉ boundary c d := by simp [boundary]
    unfold boundary at *
    simp only [ne_eq] at ih fresh
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases e : c d = c (d+1)
    · simp only [e, ne_eq, not_true_eq_false, ↓reduceIte]
      omega
    · simp only [ne_eq, e, not_false_eq_true, ↓reduceIte, Finset.card_insert_of_notMem fresh,
        Nat.mul_succ]
      omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Matching
