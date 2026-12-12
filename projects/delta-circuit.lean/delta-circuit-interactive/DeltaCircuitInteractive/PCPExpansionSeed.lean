import DeltaCircuitInteractive.PCPExpansionSeedUnion
import DeltaCircuitInteractive.PCPExpansionNumbering

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion.Seed

open Finset

variable {P : Type} [Fintype P] [DecidableEq P]

private theorem capture (p : Tuple P) (S : P → Bool) (h : 2 * weight S ≤ Fintype.card P)
    (few : 4 * (∑ x, ∑ i, bit (S x && !S (p i x))) < weight S) :
    p ∈ failures P (weight S) := by
  let edges := (univ : Finset (P × Fin 7)).filter fun z => (S z.1 && !S (p z.2 z.1)) = true
  have count : edges.card = ∑ x, ∑ i, bit (S x && !S (p i x)) := by
    unfold edges
    rw [card_filter, Fintype.sum_prod_type]
    rfl
  let ext := edges.image fun z => p z.2 z.1
  have size : ext.card ≤ edges.card := card_image_le
  obtain ⟨t, sub, _, ht⟩ := exists_subsuperset_card_eq ext.subset_univ
    (show ext.card ≤ weight S / 4 by omega) (by rw [card_univ]; omega)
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
    exact sub (mem_image.mpr ⟨(x,i), by simp [edges, hit, stay], rfl⟩)

theorem exists_seed (P : Type) [Fintype P] : ∃ p : Tuple P, CutBound p 4 := by
  classical
  obtain ⟨p, good⟩ := avoid P
  refine ⟨p, fun S small => ?_⟩
  have h := small_support S small
  exact le_of_not_gt fun few => good _ (by omega) h (capture p S h few)

variable {n : ℕ}

private def code (p : Tuple (Fin n)) : Fin ((n^n)^7) :=
  finFunctionFinEquiv fun i => finFunctionFinEquiv fun x => p i x

private theorem injective : Function.Injective (@code n) := by
  intro p q h
  have rows := finFunctionFinEquiv.injective h
  funext i
  exact Equiv.ext (congrFun (finFunctionFinEquiv.injective (congrFun rows i)))

private instance (p : Tuple (Fin n)) : Decidable (CutBound p 4) := by
  unfold CutBound
  infer_instance

private def candidates (n : ℕ) := univ.filter fun p : Tuple (Fin n) => CutBound p 4

private theorem nonempty (n : ℕ) : (candidates n).Nonempty := by
  obtain ⟨p, hp⟩ := exists_seed (Fin n)
  exact ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩⟩

/-- Search is confined to the local alphabet by the caller. -/
def select (n : ℕ) : Tuple (Fin n) :=
  letI := LinearOrder.lift' (@code n) injective
  (candidates n).min' (nonempty n)

theorem select_cut (n : ℕ) : CutBound (select n) 4 := by
  let _ := LinearOrder.lift' (@code n) injective
  exact (mem_filter.mp (min'_mem (candidates n) (nonempty n))).2

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Cloud.Expansion.Seed
