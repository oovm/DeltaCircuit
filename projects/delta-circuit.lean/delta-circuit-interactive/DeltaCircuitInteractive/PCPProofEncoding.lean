import DeltaCircuitInteractive.PCPProofSupport
import Mathlib.Data.Fintype.EquivFin

namespace DeltaCircuit.Interactive.PCP.Verifier

open Finset DeltaCircuit.Probe
open scoped Classical

variable {A X R : Type} {q : ℕ} [Fintype R] (V : Verifier X A R q)

abbrev ProofIndex (R : Type) [Fintype R] (q : ℕ) := Fin (Fintype.card R * (2^q - 1))

/-- One decoder per public input suffices for all random tapes. Only
the support of the verifier needs distinct indices. -/
theorem encoding_exists (x : X) :
    ∃ D : (ProofIndex R q → Bool) → A → Bool,
      (∀ r, Computes (fun i (u : ProofIndex R q → Bool) => u i)
        (fun u => V.accept x r (D u)) q) ∧
      ∀ w, ∃ u, ∀ r, V.accept x r (D u) = V.accept x r w := by
  obtain ⟨S, small, stable⟩ := V.proof_support x
  have bound : Fintype.card ↥S ≤ Fintype.card (ProofIndex R q) := by
    simpa only [ProofIndex, Fintype.card_coe, Fintype.card_fin] using small
  obtain ⟨embed⟩ := Function.Embedding.nonempty_of_card_le bound
  cases isEmpty_or_nonempty (ProofIndex R q) with
  | inl empty =>
    refine ⟨fun _ _ => false, ?_, ?_⟩
    · intro r
      exact ⟨fun _ => [], 0, .initial, ⟨fun _ => V.accept x r (fun _ => false),
        fun _ => rfl⟩, Nat.zero_le _⟩
    · intro w
      exact ⟨fun _ => false, stable _ w fun i hi => isEmptyElim (embed ⟨i, hi⟩)⟩
  | inr inhabited =>
    let index : A → ProofIndex R q :=
      fun i => if hi : i ∈ S then embed ⟨i, hi⟩ else Classical.choice inhabited
    refine ⟨fun u => u ∘ index, fun r => reindex_computes index (V.budget x r), ?_⟩
    intro w
    let u := Function.extend embed (fun i => w i.val) (fun _ => false)
    refine ⟨u, stable (u ∘ index) w ?_⟩
    intro i hi
    simp only [Function.comp_apply, index, dite_eq_left hi, u, embed.injective.extend_apply]

noncomputable def decodeProof (x : X) : (ProofIndex R q → Bool) → A → Bool :=
  (V.encoding_exists x).choose

noncomputable def compressed : Verifier X (ProofIndex R q) R q where
  accept x r u := V.accept x r (V.decodeProof x u)
  budget x := (V.encoding_exists x).choose_spec.1

theorem compressed_exact (x : X) (w : A → Bool) :
    ∃ u, ∀ r, V.compressed.accept x r u = V.accept x r w :=
  (V.encoding_exists x).choose_spec.2 w

end DeltaCircuit.Interactive.PCP.Verifier
