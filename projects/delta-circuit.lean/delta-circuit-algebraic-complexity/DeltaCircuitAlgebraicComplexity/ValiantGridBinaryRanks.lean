import DeltaCircuitAlgebraicComplexity.ValiantGridIndexedSources

/-! Before decoding, every cut rank of a stock or demand is a power
of two. A strict deficit therefore rounds up to the next whole bit. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K : Type} [Field K] {z y : Format (Arena d) K}
  {p c : ℝ} {h : Arena d → ℝ} {t : ℝ}

def BinaryRanks (z : Format (Arena d) K) : Prop :=
  ∀ h t, ∃ n : ℕ, levelRank h t z = 2^n

theorem binary_unit (d : ℕ) (K : Type) [Field K] : BinaryRanks (oneBox (Arena d) K) := by
  intro h t
  exact ⟨0,Cut.unit_value (Equiv.sumCompl fun i => h i < t) K⟩

theorem binary_signal (K : Type) [Field K] (g : Grid d) (S : Site d → Prop)
    (mem : ∃ i, S i) : BinaryRanks (signal K g S) := by
  classical
  obtain ⟨i,si⟩ := mem
  have e : Idle.image (place g) S (place g (.inl i)) := by
    simpa only [Idle.image,Equiv.symm_apply_apply,Sum.elim_inl] using si
  intro h t
  let cut := Equiv.sumCompl fun j => h j < t
  change ∃ n : ℕ, Cut.value cut (array K (share false (Idle.image (place g) S))) = 2^n
  rw [Cut.share_rank cut K false ⟨_,e⟩,Fintype.card_bool]
  split
  · exact ⟨1,rfl⟩
  · exact ⟨0,rfl⟩

theorem BinaryRanks.pair (a : BinaryRanks z) (b : BinaryRanks y) :
    BinaryRanks (z.pair y) := by
  let := z.finite
  let := y.finite
  intro h t
  obtain ⟨m,hm⟩ := a h t
  obtain ⟨n,hn⟩ := b h t
  refine ⟨m+n,?_⟩
  rw [pow_add,← hm,← hn]
  exact Cut.product (Equiv.sumCompl fun i => h i < t) z.data y.data

theorem Supply.binary (a : Supply d K c z p) : BinaryRanks z := by
  cases a with
  | target e => exact binary_signal K (0 : Grid d) _ ⟨_,Or.inl rfl⟩
  | diagonal g s fits => exact binary_signal K g _ (member_exists s fits)
  | link g i => exact binary_signal K g _ ⟨_,Or.inr rfl⟩

theorem Stock.binary (a : Stock d K c z p) : BinaryRanks z := by
  induction a with
  | empty => exact binary_unit d K
  | push _ s ih => exact ih.pair s.binary

theorem Targets.binary (a : Targets d K c y p) : BinaryRanks y := by
  induction a with
  | empty => exact binary_unit d K
  | single e => exact (Supply.target (c := c) (K := K) e).binary
  | pair _ _ i j => exact i.pair j

theorem BinaryRanks.pos (a : BinaryRanks y) (h : Arena d → ℝ) (t : ℝ) :
    0 < levelRank h t y := by
  obtain ⟨n,eq⟩ := a h t
  rw [eq]
  positivity

theorem BinaryRanks.round {m : ℕ} (a : BinaryRanks y) (b : BinaryRanks z)
    (small : 2^m * levelRank h t z < levelRank h t y) :
    2^(m+1) * levelRank h t z ≤ levelRank h t y := by
  obtain ⟨i,ei⟩ := a h t
  obtain ⟨j,ej⟩ := b h t
  rw [ei,ej,← pow_add] at small ⊢
  have lt := (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp small
  exact Nat.pow_le_pow_right (by decide) (by omega)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
