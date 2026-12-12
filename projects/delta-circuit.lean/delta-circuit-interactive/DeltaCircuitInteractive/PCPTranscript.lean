import DeltaCircuitInteractive.PCPLocality

namespace DeltaCircuit.Interactive.PCP

open Finset DeltaCircuit.Probe DeltaCircuit.Budget

variable {A X R : Type} {q : ℕ}

/-- The fiber of a realized transcript is exactly a subcube. The next
address is fixed once the earlier answers match. -/
theorem run_fiber {h : History (A → Bool)}
    (path : Run (Ask (fun i (w : A → Bool) => w i)) (fun _ => []) h q)
    (w : A → Bool) :
    ∃ S : Finset A, S.card ≤ q ∧
      ∀ z, h z = h w ↔ ∀ i ∈ S, z i = w i := by
  classical
  induction path with
  | initial => exact ⟨∅, by simp, by simp⟩
  | @extend h h' k c _ step ih =>
    obtain ⟨rfl, ask, update⟩ := step
    change ∀ z, h' z = z (ask (h z)) :: h z at update
    obtain ⟨S, small, eq⟩ := ih
    refine ⟨insert (ask (h w)) S, (card_insert_le _ _).trans (Nat.succ_le_succ small), ?_⟩
    intro z
    rw [update, update, List.cons.injEq, forall_mem_insert, ← eq]
    exact and_congr_left fun same => by rw [same]

/-- A single strategy for a fixed public input and tape, shared by all proofs. -/
structure Transcripts (A : Type) (q : ℕ) (f : (A → Bool) → Bool) where
  hist : History (A → Bool)
  labels : Finset (List Bool)
  size : labels.card ≤ 2^q
  covers : ∀ w, hist w ∈ labels
  decides : ∀ w z, hist w = hist z → f w = f z
  fiber : ∀ w, ∃ S : Finset A, S.card ≤ q ∧
    ∀ z, hist z = hist w ↔ ∀ i ∈ S, z i = w i

theorem transcripts_exist {f : (A → Bool) → Bool}
    (budget : Computes (fun i (w : A → Bool) => w i) f q) :
    Nonempty (Transcripts A q f) := by
  obtain ⟨h, k, path, decode, cost⟩ := budget
  obtain ⟨_, H, _, size, covers, _⟩ := run_support path
  refine ⟨⟨h, H, size.trans (Nat.pow_le_pow_right (by decide) cost), covers,
    (decodes_iff f h).mp decode, ?_⟩⟩
  intro w
  obtain ⟨S, small, eq⟩ := run_fiber path w
  exact ⟨S, small.trans cost, eq⟩

noncomputable def Verifier.transcripts (V : Verifier X A R q) (x : X) (r : R) :
    Transcripts A q (V.accept x r) :=
  Classical.choice (transcripts_exist (V.budget x r))

end DeltaCircuit.Interactive.PCP
