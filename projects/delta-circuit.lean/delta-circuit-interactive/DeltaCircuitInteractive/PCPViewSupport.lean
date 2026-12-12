import DeltaCircuitInteractive.PCPViewCircuit

namespace DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View

open Finset Cloud

variable {P : Type} {d q t : ℕ}

variable {V R : Type} [Fintype R] [DecidableEq V] (E : Instance V R q)

/-- Use one table entry for each distinct vertex occurring at an endpoint. -/
def used := univ.image (owner E)

def restrictEdges : Instance ↥(used E) R q := fun r =>
  ⟨⟨(E r).left, mem_image.mpr ⟨(r,false), mem_univ _, rfl⟩⟩,
   ⟨(E r).right, mem_image.mpr ⟨(r,true), mem_univ _, rfl⟩⟩, (E r).allow⟩

theorem used_bound : Fintype.card ↥(used E) ≤ Fintype.card R * 2 := by
  rw [Fintype.card_coe]
  have h := card_image_le (s := univ) (f := owner E)
  simpa only [used, card_univ, Port, Fintype.card_prod, Fintype.card_bool] using h

theorem restrict_score (a : V → Fin q) :
    violated (restrictEdges E) (fun v => a v.val) = violated E a := rfl

variable [NeZero q]

def extendLabel (a : ↥(used E) → Fin q) (v : V) := if h : v ∈ used E then a ⟨v,h⟩ else 0

theorem extend_score (a : ↥(used E) → Fin q) :
    violated E (extendLabel E a) = violated (restrictEdges E) a := by
  have eq : (fun v : ↥(used E) => extendLabel E a v.val) = a := by
    funext v
    simp [extendLabel, v.property]
  rw [← restrict_score, eq]

theorem restrict_iff : Sat (restrictEdges E) ↔ Sat E := by
  constructor
  · rintro ⟨a, ok⟩
    refine ⟨extendLabel E a, (violated_zero_iff _ _).mp ?_⟩
    rw [extend_score]
    exact (violated_zero_iff _ _).mpr ok
  · rintro ⟨a, ok⟩
    exact ⟨fun v => a v.val, ok⟩

theorem restrict_far {u v : ℕ} (h : Far E u v) : Far (restrictEdges E) u v := by
  intro a
  rw [← extend_score]
  exact h _

omit [NeZero q] in
theorem restricted_proof_size :
    Fintype.card (Address ↥(used E) R q) ≤ Fintype.card R * (2 * 2^q + 2^(q*q)) := by
  rw [address_count, Nat.mul_add, ← Nat.mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (used_bound E)) _

end DeltaCircuit.Interactive.PCP.Hadamard.Alphabet.Walk.View
