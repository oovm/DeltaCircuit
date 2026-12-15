import DeltaCircuitAlgebraicComplexity.ValiantWireLoadDeficit

/-! Count a crossing pattern once, even when many summands realize it,
its two factors are exchanged, or unsplit wires change sides. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {w q : ℕ}
  {a : I → Ends E Bool} {o : Ends E (Fin w)}

namespace Digits

def signature (c : Ends E Bool) : Set (E → ℤ) := Set.range (signAt c)

abbrev Patterns (a : I → Ends E Bool) := Set.range (fun i => signature (a i))

def selected (a : I → Ends E Bool) (s : Patterns a) : I :=
  Classical.choose s.property

def representatives (a : I → Ends E Bool) (s : Patterns a) := a (selected a s)

omit [Fintype E] [Fintype I] in
theorem represents (s : Patterns a) : signature (representatives a s) = s.val :=
  Classical.choose_spec s.property

omit [Fintype E] [Fintype I] in
theorem covers_patterns (a : I → Ends E Bool) (b : E → ℕ) :
    Covers (representatives a) b a := by
  intro i
  let s : Patterns a := ⟨signature (a i),i,rfl⟩
  refine ⟨s,fun t => ?_⟩
  have mem : signAt (representatives a s) t ∈ signature (a i) := by
    change _ ∈ s.val
    rw [← represents s]
    exact ⟨t,rfl⟩
  obtain ⟨r,eq⟩ := mem
  exact ⟨r,fun e _ => congrFun eq e⟩

def crowded (L : ℕ) (a : I → Ends E Bool) (i : I) :=
  (univ.filter fun e => (a i).1 e ≠ (a i).2 e ∧ L < loadAt (representatives a) e).card

theorem split_load (L : ℕ) (a : I → Ends E Bool) (i : I) :
    crossings (a i) = budgetAt (light L (representatives a)) (a i) + crowded L a i := by
  simp only [crossings,budgetAt,crowded,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h : (a i).1 e ≠ (a i).2 e
  · by_cases hl : loadAt (representatives a) e ≤ L
    · simp [h,light,hl,not_lt.mpr hl]
    · simp [h,light,hl,lt_of_not_ge hl]
  · simp [h]

end Digits
open Digits

theorem Realizes.crowded_row (h : Realizes K a o) {m L p : ℕ}
    (wide : ∀ i, m ≤ crossings (a i)) (hL : 0 < L) (large : (2^L)^(L*p) ≤ w)
    (cheap : Fintype.card I < w^p) :
    ∃ i, m ≤ L*p + crowded L a i := by
  obtain ⟨s,few⟩ := h.few_light (representatives a) (covers_patterns a _) hL large cheap
  refine ⟨selected a s,(wide (selected a s)).trans ?_⟩
  rw [split_load L]
  exact Nat.add_le_add_right few _

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
