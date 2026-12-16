import DeltaCircuitAlgebraicComplexity.ValiantWireFacingPretender

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}


/-- A box specifies an unordered pair on each wire. It is invariant
under all the independent endpoint swaps, including in characteristic two. -/
def sameBox (z x : Input E w) : Prop :=
  ∀ e, (x.1 e = z.1 e ∧ x.2 e = z.2 e) ∨ (x.1 e = z.2 e ∧ x.2 e = z.1 e)

def box (K : Type) [Field K] (z : Input E w) : Table E K w :=
  fun x => if sameBox z x then 1 else 0

omit [Fintype E] in
theorem box_open (z : Input E w) : OpenOn ∅ (box K z) := by
  intro s _ x
  have same : sameBox z (orient s x) ↔ sameBox z x := by
    apply forall_congr'
    intro e
    cases he : s e <;> simp [orient,he] <;> tauto
  by_cases h : sameBox z x <;> simp [box,same,h]

def isolate (z : Input E w) (t : E → Fin w → K) (x : Input E w) : K :=
  box K z x * ∏ e ∈ mismatch z, (t e (x.1 e) - t e (z.2 e))

theorem isolate_off {z x : Input E w} (t : E → Fin w → K) (ne : x ≠ z) :
    isolate z t x = 0 := by
  by_cases h : sameBox z x
  · have bad : ∃ e, x.1 e ≠ z.1 e := by
      by_contra! good
      apply ne
      refine Prod.ext (funext good) (funext fun e => ?_)
      rcases h e with pair | pair
      · exact pair.2
      · exact pair.2.trans ((good e).symm.trans pair.1)
    obtain ⟨e,diff⟩ := bad
    have flip := (h e).resolve_left (fun pair => diff pair.1)
    have mem : e ∈ mismatch z := mem_filter.mpr
      ⟨mem_univ _,fun eq => diff (flip.1.trans eq.symm)⟩
    exact mul_eq_zero_of_right _ (prod_eq_zero mem (by rw [flip.1,sub_self]))
  · simp [isolate,box,h]

theorem isolate_on {z : Input E w} {t : E → Fin w → K}
    (sep : ∀ e ∈ mismatch z, t e (z.1 e) ≠ t e (z.2 e)) :
    isolate z t z ≠ 0 := by
  have same : sameBox z z := fun _ => Or.inl ⟨rfl,rfl⟩
  unfold isolate
  apply mul_ne_zero (by simp [box,same])
  exact prod_ne_zero_iff.mpr fun e he => sub_ne_zero.mpr (sep e he)

theorem read_isolate (F : Table E K w) (z : Input E w) (t : E → Fin w → K) :
    pairing (isolate z t) F = isolate z t z * F z := by
  unfold pairing
  exact sum_eq_single_of_mem z (mem_univ _)
    (fun x _ ne => by rw [isolate_off t ne,zero_mul])

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
