import DeltaCircuitInteractive.PCPFGLSS

namespace DeltaCircuit.Interactive.PCP.FGLSS

open Finset
open scoped Classical

variable {A R : Type} {k : ℕ} (I : Instance A R k)

/-- Tapes satisfied by one fixed proof, retaining their multiplicities. -/
abbrev Hits (w : A → Bool) := {r : R // (I r).holds w = true}

def select (w : A → Bool) : Hits I w ↪ Vertex I where
  toFun r := ⟨r.val, fun i => w i.val, r.property⟩
  inj' := fun _ _ h => Subtype.ext (congrArg Sigma.fst h)

/-- All answers compatible with the table come from its satisfied tapes. -/
theorem recover (w : A → Bool) (v : Vertex I)
    (agree : ∀ i : ↥(I v.1).scope, w i.val = v.2.val i) :
    ∃ r : Hits I w, select I w r = v := by
  rcases v with ⟨r, b, hb⟩
  have eq : (fun i : ↥(I r).scope => w i.val) = b := funext agree
  subst b
  exact ⟨⟨r, hb⟩, rfl⟩

variable [Fintype R]

theorem hits_card (w : A → Bool) : Fintype.card (Hits I w) = score I w := by
  unfold Hits score
  rw [Fintype.card_subtype, ← sum_filter]
  simp

theorem score_le_indepNum (w : A → Bool) : score I w ≤ (graph I).indepNum := by
  let S := univ.map (select I w)
  have ind : (graph I).IsIndepSet S := by
    apply (graph I).isIndepSet_iff.mpr
    intro u hu v hv _
    obtain ⟨r, _, rfl⟩ := mem_map.mp hu
    obtain ⟨t, _, rfl⟩ := mem_map.mp hv
    rintro ⟨i, hi, hj, ne⟩
    exact ne rfl
  simpa only [S, card_map, card_univ, hits_card] using ind.card_le_indepNum

/-- The same proof realizes the whole independent set; taking a maximum
does not require the address space to be finite. -/
theorem optimum : ∃ w, score I w = (graph I).indepNum := by
  obtain ⟨S, hs⟩ := (graph I).exists_isNIndepSet_indepNum
  obtain ⟨w, hw⟩ := glue I S hs.isIndepSet
  have sub : S ⊆ univ.map (select I w) := by
    intro v hv
    obtain ⟨r, hr⟩ := recover I w v (hw v hv)
    exact mem_map.mpr ⟨r, mem_univ _, hr⟩
  refine ⟨w, le_antisymm (score_le_indepNum I w) ?_⟩
  simpa only [card_map, card_univ, hits_card, hs.card_eq] using card_le_card sub

end DeltaCircuit.Interactive.PCP.FGLSS
