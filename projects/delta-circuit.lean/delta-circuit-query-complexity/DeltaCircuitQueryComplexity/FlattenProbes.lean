import DeltaCircuitQueryComplexity.FixedResponse
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Prod

namespace DeltaCircuit.QueryComplexity

open DeltaCircuit.Budget DeltaCircuit.Probe

variable {X Q : Type} {answer : Q → X → Bool} {f : X → Bool} {b : ℕ}

/-- Collect all possible questions and transcripts together, so no description
size or computability assumption on the adaptive choice function is needed. -/
theorem collect_questions {h : History X} {k : ℕ}
    (run : Run (Ask answer) (fun _ => []) h k) :
    ∃ (qs : Finset Q) (hist : Finset (List Bool)),
      qs.card + 1 ≤ 2^k ∧ hist.card ≤ 2^k ∧ (∀ x, h x ∈ hist) ∧
      ∀ x y, (∀ q ∈ qs, answer q x = answer q y) → h x = h y := by
  classical
  induction run with
  | initial => exact ⟨∅, {[]}, by simp⟩
  | @extend old next n cost path step ih =>
    obtain ⟨qs, hist, budget, count, covers, sameHist⟩ := ih
    obtain ⟨rfl, choose, update⟩ := step
    let added := hist.image choose
    let pairs := (Finset.univ : Finset Bool) ×ˢ hist
    refine ⟨qs ∪ added, pairs.image (fun p => p.1 :: p.2), ?_, ?_, ?_, ?_⟩
    · have a : added.card ≤ hist.card := Finset.card_image_le
      have u := Finset.card_union_le qs added
      rw [pow_succ]
      omega
    · refine Finset.card_image_le.trans ?_
      rw [show pairs.card = 2 * hist.card by simp [pairs], pow_succ]
      omega
    · intro x
      rw [update]
      exact Finset.mem_image.mpr ⟨(answer (choose (old x)) x, old x),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, covers x⟩, rfl⟩
    · intro x y agree
      have eq := sameHist x y fun q hq => agree q (Finset.mem_union_left _ hq)
      have hit := agree (choose (old y))
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨old y, covers y, rfl⟩))
      rw [update, update, eq, hit]

theorem flatten (ok : Computes answer f b) : Fixed answer f (2^b - 1) := by
  classical
  obtain ⟨h, k, run, done, le⟩ := ok
  obtain ⟨qs, _, size, _, _, sameHist⟩ := collect_questions run
  have bound := size.trans (Nat.pow_le_pow_right (by decide : 0 < 2) le)
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe qs)).symm
  refine ⟨qs.card, by omega, fun i => (e i).val, ?_⟩
  intro x y agree
  apply (decodes_iff f h).mp done x y
  apply sameHist
  intro q hq
  obtain ⟨i, eq⟩ := e.surjective ⟨q,hq⟩
  simpa only [eq] using agree i

end DeltaCircuit.QueryComplexity
