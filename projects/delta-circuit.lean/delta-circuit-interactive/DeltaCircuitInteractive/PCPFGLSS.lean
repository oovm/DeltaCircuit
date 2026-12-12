import DeltaCircuitInteractive.PCPConstraints
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi

/-! The FGLSS conflict graph for finite Boolean constraint systems. -/

namespace DeltaCircuit.Interactive.PCP.FGLSS

open Finset
open scoped Classical

variable {A R : Type} {k : ℕ} (I : Instance A R k)

/-- The tape is part of the vertex, even for identical constraints. -/
abbrev Vertex := Σ r : R, {b : ↥(I r).scope → Bool // (I r).check b = true}

def conflict (u v : Vertex I) : Prop :=
  ∃ i : A, ∃ hu : i ∈ (I u.1).scope, ∃ hv : i ∈ (I v.1).scope,
    u.2.val ⟨i, hu⟩ ≠ v.2.val ⟨i, hv⟩

def graph : SimpleGraph (Vertex I) where
  Adj := conflict I
  symm := by
    constructor
    rintro u v ⟨i, hu, hv, ne⟩
    exact ⟨i, hv, hu, Ne.symm ne⟩
  loopless := by
    constructor
    rintro u ⟨i, hu, hv, ne⟩
    exact ne rfl

/-- Each width-k constraint supplies at most 2^k local answers. -/
theorem vertex_bound [Fintype R] :
    Fintype.card (Vertex I) ≤ Fintype.card R * 2^k := by
  unfold Vertex
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : R, 2^k := by
      refine sum_le_sum fun r _ => ?_
      refine (Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun b =>
        (I r).check b = true))).trans ?_
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
      exact Nat.pow_le_pow_right (by decide) (I r).width
    _ = _ := by simp

/-- Every independent set is consistent with one table, chosen before the tape. -/
theorem glue (S : Set (Vertex I)) (ind : (graph I).IsIndepSet S) :
    ∃ w : A → Bool, ∀ v ∈ S, ∀ i : ↥(I v.1).scope, w i.val = v.2.val i := by
  classical
  let marked (i : A) := ∃ u ∈ S, ∃ hu : i ∈ (I u.1).scope, u.2.val ⟨i, hu⟩ = true
  refine ⟨fun i => decide (marked i), ?_⟩
  intro v hv i
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, hi, hit⟩
    by_cases eq : u = v
    · subst u
      exact hit
    · have agree : u.2.val ⟨i.val, hi⟩ = v.2.val i := by
        by_contra ne
        exact ((graph I).isIndepSet_iff.mp ind hu hv eq) ⟨i.val, hi, i.property, ne⟩
      exact agree.symm.trans hit
  · exact fun hit => ⟨v, hv, i.property, hit⟩

end DeltaCircuit.Interactive.PCP.FGLSS
