import DeltaCircuitInteractive.PCPExpansionUnion

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion

open Finset

variable {P : Type} [Fintype P] [DecidableEq P]

def support (S : P → Bool) := univ.filter fun x => S x = true

def leaving (p : Family P) (S : P → Bool) :=
  (univ : Finset (P × Fin 8)).filter fun z => (S z.1 && !S (p z.2 z.1)) = true

omit [DecidableEq P] in
theorem leaving_count (p : Family P) (S : P → Bool) :
    (leaving p S).card = ∑ x, ∑ i, bit (S x && !S (p i x)) := by
  rw [leaving, card_filter, Fintype.sum_prod_type]
  rfl

omit [DecidableEq P] in
theorem support_count (S : P → Bool) : (support S).card = weight S := by
  rw [support, card_filter]
  rfl

omit [DecidableEq P] in
theorem small_support (S : P → Bool) (h : weight S ≤ weight (fun x => !S x)) :
    2 * weight S ≤ Fintype.card P := by
  have eq : weight S + weight (fun x => !S x) = Fintype.card P := by
    rw [weight, weight, ← sum_add_distrib]
    refine (sum_congr rfl (g := fun _ => 1) ?_).trans (by simp)
    intro x _
    cases S x <;> rfl
  omega

/-- Every external destination is witnessed by at least one leaving edge.
Pad the destinations to a fixed size for the union bound. -/
theorem captured (p : Family P) (S : P → Bool) (h : 2 * weight S ≤ Fintype.card P)
    (few : 16 * (leaving p S).card < weight S) : p ∈ layer P (weight S) := by
  let ext := (leaving p S).image fun z => p z.2 z.1
  have size : ext.card ≤ (leaving p S).card := card_image_le
  obtain ⟨t, sub, _, ht⟩ := exists_subsuperset_card_eq ext.subset_univ
    (show ext.card ≤ weight S / 16 by omega) (by rw [card_univ]; omega)
  refine mem_biUnion.mpr ⟨(support S,t), mem_product.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _, support_count S⟩,
      mem_powersetCard.mpr ⟨subset_univ _, ht⟩⟩, ?_⟩
  refine Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _, ?_⟩
  refine mem_powersetCard.mpr ⟨?_, card_map (p i).toEmbedding⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  have hit := (mem_filter.mp hx).2
  by_cases stay : S (p i x) = true
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, stay⟩)
  · apply mem_union_right
    exact sub (mem_image.mpr ⟨(x,i), by simp [leaving, hit, stay], rfl⟩)

theorem exists_cut (P : Type) [Fintype P] : ∃ p : Family P, CutBound p 16 := by
  classical
  obtain ⟨p, avoid⟩ := avoiding P
  refine ⟨p, fun S h => ?_⟩
  rw [← leaving_count]
  have small := small_support S h
  exact le_of_not_gt fun few => avoid _ (by omega) small (captured p S small few)

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion
