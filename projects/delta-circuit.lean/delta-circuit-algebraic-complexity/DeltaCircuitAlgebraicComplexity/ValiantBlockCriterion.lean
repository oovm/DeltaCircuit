import DeltaCircuitAlgebraicComplexity.ValiantFullDemandBlock

/-! A single block, repeated with a common cap, tests all multiplicities
of target wires. Its constant loss does not depend on the power. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d : ℕ} {K : Type} [Field K] {c p : ℝ} {x : Format (Arena d) K}

theorem copies_join (z : Format (Arena d) K) (m n : ℕ) :
    Locally ((copies z m).pair (copies z n)) (copies z (m+n)) := by
  induction m with
  | zero =>
    rw [zero_add]
    exact .rename (Equiv.punitProd (copies z n).alphabet).symm (fun _ => (one_mul _).symm)
  | succ m ih =>
    rw [Nat.succ_add]
    have h : Locally ((z.pair (copies z m)).pair (copies z n))
        (z.pair ((copies z m).pair (copies z n))) :=
      .rename (Equiv.prodAssoc z.alphabet (copies z m).alphabet
        (copies z n).alphabet).symm (fun _ => (mul_assoc _ _ _).symm)
    exact h.comp ((Locally.id z).product ih)

theorem Targets.complete (h : Targets d K c x p) :
    ∃ m : ℕ, Completion c x p (Grid.copies (fullBlock d K) m) ((Real.exp (2/c)^d)^m) := by
  induction h with
  | empty =>
    refine ⟨0,?_⟩
    rw [pow_zero]
    exact .refl _ _ _
  | single i =>
    refine ⟨1,?_⟩
    rw [pow_one]
    exact (complete_one K c i).transport
      (.rename (Equiv.prodPUnit (fullBlock d K).alphabet) (fun _ => mul_one _)) rfl
  | pair _ _ i j =>
    obtain ⟨m,l⟩ := i
    obtain ⟨n,r⟩ := j
    exact ⟨m+n,(l.pair r).transport (copies_join _ m n) (pow_add _ m n).symm⟩

def BlockBound (d : ℕ) (K : Type) [Field K] (c : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ (N : ℕ) (B : ℝ), 0 < B → ∀ k : ℕ,
    UnderCap c (copies (fullBlock d K) N) B k → (Real.exp (2/c)^d)^N ≤ D * (k*B)

theorem block_iff_power : BlockBound d K c ↔ PowerBound d K c := by
  constructor
  · rintro ⟨D,hD,H⟩ u q h
    refine ⟨D,hD,?_⟩
    intro N b hb k w
    obtain ⟨m,a⟩ := (h.copies N).complete
    obtain ⟨t,ht,he,g⟩ := a.transfer w
    apply le_of_mul_le_mul_left _ ht
    rw [he]
    exact (H m (t*b) (mul_pos ht hb) k g).trans_eq (by ring)
  · exact fun h => h (full_targets d K c)

theorem block_iff_flat : BlockBound d K c ↔ FlatBound d K c :=
  block_iff_power.trans power_iff_flat

theorem block_iff_gauge (hc : 0 < c) :
    BlockBound d K c ↔ ∃ F : Gauge (Arena d) K, Tests (F.cost c hc.le) :=
  block_iff_flat.trans (flat_iff_forward.trans (forward_iff_gauge hc))

theorem separation_of_block_bound (h : ∀ M : ℕ, ∃ d : ℕ, M ≤ d ∧
    ∃ c : ℝ, 0 < c ∧ BlockBound d K c) : VF K ⊂ VBP K := by
  apply separation_of_power_bound
  intro M
  obtain ⟨d,hd,c,hc,b⟩ := h M
  exact ⟨d,hd,c,hc,block_iff_power.mp b⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
