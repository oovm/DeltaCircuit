import DeltaCircuitInteractive.PCP
import Mathlib.Data.Finset.Card

namespace DeltaCircuit.Interactive.PCP

open Finset DeltaCircuit.Probe DeltaCircuit.Budget

variable {A X R : Type} {q : ℕ}

/-- The two bounds track all possible answer histories and the union of
the proof addresses used to generate them. Neither depends on a proof. -/
theorem run_support {h : History (A → Bool)}
    (path : Run (Ask (fun i (w : A → Bool) => w i)) (fun _ => []) h q) :
    ∃ (S : Finset A) (H : Finset (List Bool)),
      S.card < 2^q ∧ H.card ≤ 2^q ∧ (∀ w, h w ∈ H) ∧
      ∀ w z, (∀ i ∈ S, w i = z i) → h w = h z := by
  classical
  induction path with
  | initial =>
    refine ⟨∅, {[]}, by simp, by simp, by simp, fun _ _ _ => rfl⟩
  | @extend h h' k c _ step ih =>
    obtain ⟨rfl, ask, update⟩ := step
    change ∀ w, h' w = w (ask (h w)) :: h w at update
    obtain ⟨S, H, small, count, covers, stable⟩ := ih
    refine ⟨S ∪ H.image ask, H.image (List.cons false) ∪ H.image (List.cons true),
      ?_, ?_, ?_, ?_⟩
    · have bound := (card_union_le S (H.image ask)).trans
        (Nat.add_le_add_left (card_image_le (f := ask) (s := H)) _)
      rw [pow_succ]
      omega
    · have bound := (card_union_le (H.image (List.cons false)) (H.image (List.cons true))).trans
        (Nat.add_le_add card_image_le card_image_le)
      rw [pow_succ]
      omega
    · intro w
      rw [update]
      cases w (ask (h w)) with
      | false => exact mem_union_left _ (mem_image_of_mem _ (covers w))
      | true => exact mem_union_right _ (mem_image_of_mem _ (covers w))
    · intro w z agree
      have eq := stable w z (fun i hi => agree i (mem_union_left _ hi))
      have hit := agree (ask (h w)) (mem_union_right _ (mem_image_of_mem _ (covers w)))
      rw [update, update, hit, eq]

/-- All branches of a q-query strategy fit into a single local predicate.
Agreement on its scope suffices even if the addresses are chosen adaptively. -/
theorem Verifier.locality (V : Verifier X A R q) (x : X) (r : R) :
    ∃ S : Finset A, S.card ≤ 2^q - 1 ∧
      ∀ w z : A → Bool, (∀ i ∈ S, w i = z i) → V.accept x r w = V.accept x r z := by
  obtain ⟨h, k, path, ⟨read, ok⟩, cost⟩ := V.budget x r
  obtain ⟨S, _, small, _, _, stable⟩ := run_support path
  have size := small.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) cost)
  refine ⟨S, by omega, fun w z agree => ?_⟩
  rw [← ok, ← ok, stable w z agree]

end DeltaCircuit.Interactive.PCP
