import DeltaCircuitAlgebraicComplexity.ValiantSlotOrder

/-! A scale-k cluster is named by the bucket containing the start of
the first subtree of size at most k on the path to a leaf. -/

namespace DeltaCircuit.AlgebraicComplexity.Valiant.Mixed.Profile

variable {I : Type} [DecidableEq I]

def position (base : ℕ) : Profile I → I → ℕ
  | .tip _, _ => base
  | .node _ l r, i =>
    if i ∈ l.slots then position base l i else position (base+l.leaves) r i

def bucket (k base : ℕ) : Profile I → I → ℕ
  | .tip _, _ => base / k
  | .node _ l r, i =>
    if l.leaves + r.leaves ≤ k then base / k
    else if i ∈ l.slots then bucket k base l i else bucket k (base+l.leaves) r i

theorem position_range (s : Profile I) (base : ℕ) {i : I} (hi : i ∈ s.slots) :
    base ≤ s.position base i ∧ s.position base i < base+s.leaves := by
  induction s generalizing base with
  | tip => simp [position, leaves]
  | node j l r il ir =>
    rw [position, leaves]
    split
    · rename_i hl
      have := il base hl
      omega
    · rename_i hl
      have := ir (base+l.leaves) (by simpa [slots, hl] using hi)
      omega

theorem position_inj (s : Profile I) (base : ℕ) :
    Set.InjOn (s.position base) {i | i ∈ s.slots} := by
  induction s generalizing base with
  | tip i =>
    intro x hx y hy _
    simp [slots] at hx hy
    exact hx.trans hy.symm
  | node j l r il ir =>
    intro x hx y hy eq
    simp only [Set.mem_ofPred_eq, slots, List.mem_append] at hx hy
    simp only [position] at eq
    split at eq <;> split at eq
    · exact il base (by assumption) (by assumption) eq
    · rename_i xl yl
      have := l.position_range base xl
      have := r.position_range (base+l.leaves) (hy.resolve_left yl)
      omega
    · rename_i xl yl
      have := r.position_range (base+l.leaves) (hx.resolve_left xl)
      have := l.position_range base yl
      omega
    · exact ir _ (hx.resolve_left (by assumption)) (hy.resolve_left (by assumption)) eq

theorem bucket_origin (s : Profile I) {k : ℕ} (hk : 0 < k) (base : ℕ)
    {i : I} (hi : i ∈ s.slots) :
    ∃ p, base ≤ p ∧ p ≤ s.position base i ∧ s.position base i < p+k ∧
      s.bucket k base i = p / k := by
  induction s generalizing base with
  | tip => exact ⟨base, le_rfl, le_rfl, Nat.lt_add_of_pos_right hk, rfl⟩
  | node j l r il ir =>
    rw [bucket]
    split
    · rename_i h
      have range := position_range (.node j l r) base hi
      rw [leaves] at range
      exact ⟨base, le_rfl, range.1, by omega, rfl⟩
    · rw [position]
      split
      · exact il _ (by assumption)
      · rename_i hl
        obtain ⟨p, hp, rest⟩ := ir (base+l.leaves) (by simpa [slots, hl] using hi)
        exact ⟨p, by omega, rest⟩

theorem bucket_span (s : Profile I) {k : ℕ} (hk : 0 < k) (base : ℕ)
    {i : I} (hi : i ∈ s.slots) :
    s.bucket k base i * k ≤ s.position base i ∧
      s.position base i < s.bucket k base i * k + 2*k := by
  obtain ⟨p, _, lo, up, eq⟩ := s.bucket_origin hk base hi
  rw [eq]
  have div := Nat.div_add_mod p k
  rw [Nat.mul_comm k] at div
  have := Nat.mod_lt p hk
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Mixed.Profile
