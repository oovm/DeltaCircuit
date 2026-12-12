import DeltaCircuitInteractive.PCPScheduleGraph
import DeltaCircuitInteractive.PCPFGLSSGap

namespace DeltaCircuit.Interactive.PCP.Strategy

open Finset

variable {A X R : Type} [DecidableEq A] {q : ℕ} (P : Strategy X A R q) (x : X)

def picked (w : A → Bool) : {r : R // P.verifier.accept x r w = true} ↪ P.Node x where
  toFun r := ⟨r.val, (P.plan x r.val).play w,
    List.mem_toFinset.mpr ((P.mem_accepting x).mpr ⟨w, rfl, r.property⟩)⟩
  inj' := fun _ _ eq => Subtype.ext (congrArg Sigma.fst eq)

variable [Fintype R]

theorem picked_card (w : A → Bool) :
    (univ.map (P.picked x w)).card = P.verifier.accepted x w := by
  unfold Verifier.accepted
  rw [card_map, card_univ, Fintype.card_subtype, ← sum_filter]
  simp

theorem accepted_le (w : A → Bool) : P.verifier.accepted x w ≤ (P.graph x).indepNum := by
  have ind : (P.graph x).IsIndepSet (univ.map (P.picked x w)) := by
    apply (P.graph x).isIndepSet_iff.mpr
    intro u hu v hv _
    obtain ⟨r, _, rfl⟩ := mem_map.mp hu
    obtain ⟨s, _, rfl⟩ := mem_map.mp hv
    exact fun bad => Bool.false_ne_true
      ((no_clash ((P.plan x r.val).play_matches w) ((P.plan x s.val).play_matches w)).symm.trans bad)
  rw [← P.picked_card x w]
  exact ind.card_le_indepNum

theorem restored_score (S : Finset (P.Node x)) (ind : (P.graph x).IsIndepSet S) :
    S.card ≤ P.verifier.accepted x (P.restore x S.toList) := by
  have ok : (P.graph x).IsIndepSet {v | v ∈ S.toList} := by
    have eq : {v | v ∈ S.toList} = (↑S : Set (P.Node x)) := by
      ext v
      exact mem_toList
    rw [eq]
    exact ind
  rw [← P.picked_card]
  apply card_le_card
  rintro ⟨r, t⟩ hv
  obtain ⟨eq, pass⟩ := P.restore_correct x ok ⟨r, t⟩ (mem_toList.mpr hv)
  exact mem_map.mpr ⟨⟨r, pass⟩, mem_univ _, congrArg (Sigma.mk r) (Subtype.ext eq)⟩

theorem optimum : ∃ w, P.verifier.accepted x w = (P.graph x).indepNum := by
  obtain ⟨S, hs⟩ := (P.graph x).exists_isNIndepSet_indepNum
  refine ⟨P.restore x S.toList, le_antisymm (P.accepted_le x _) ?_⟩
  exact hs.card_eq ▸ P.restored_score x S hs.isIndepSet

theorem graph_gap (yes no : X → Prop) (c s : ℕ) :
    (P.verifier.Complete yes c ∧ P.verifier.Sound no s) ↔
      (∀ y, yes y → c ≤ (P.graph y).indepNum) ∧
      (∀ y, no y → (P.graph y).indepNum ≤ s) :=
  P.verifier.gap_of_optimum (fun y => (P.graph y).indepNum)
    (fun y => P.accepted_le y) (fun y => P.optimum y) yes no c s

end DeltaCircuit.Interactive.PCP.Strategy
