import DeltaCircuitInteractive.PCPProofEncoding

namespace DeltaCircuit.Interactive.PCP.Verifier

variable {X A R : Type} {q : ℕ} [Fintype R] (V : Verifier X A R q)

/-- Every accepted count, not just the optimum, occurs on both sides. -/
theorem compressed_counts (x : X) (n : ℕ) :
    (∃ u, V.compressed.accepted x u = n) ↔ ∃ w, V.accepted x w = n := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨V.decodeProof x u, hu⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨u, hu⟩ := V.compressed_exact x w
    refine ⟨u, ?_⟩
    simp only [accepted, hu]

theorem compressed_gap (yes no : X → Prop) (c s : ℕ) :
    (V.compressed.Complete yes c ∧ V.compressed.Sound no s) ↔
      (V.Complete yes c ∧ V.Sound no s) := by
  constructor
  · rintro ⟨hc, hs⟩
    constructor
    · intro x hx
      obtain ⟨u, hu⟩ := hc x hx
      exact ⟨V.decodeProof x u, hu⟩
    · intro x hx w
      obtain ⟨u, hu⟩ := (V.compressed_counts x _).mpr ⟨w, rfl⟩
      exact hu ▸ hs x hx u
  · rintro ⟨hc, hs⟩
    constructor
    · intro x hx
      obtain ⟨w, hw⟩ := hc x hx
      obtain ⟨u, hu⟩ := (V.compressed_counts x _).mpr ⟨w, rfl⟩
      exact ⟨u, hu.symm ▸ hw⟩
    · exact fun x hx u => hs x hx (V.decodeProof x u)

/-- A polynomial tape count and constant query budget suffice for a
polynomial proof length, independently of the original address space. -/
theorem proof_length_of_tapes (n d b : ℕ) (tapes : Fintype.card R ≤ b * n^d) :
    Fintype.card (ProofIndex R q) ≤ (b * (2^q - 1)) * n^d := by
  unfold ProofIndex
  rw [Fintype.card_fin, mul_right_comm b]
  exact Nat.mul_le_mul_right _ tapes

end DeltaCircuit.Interactive.PCP.Verifier
