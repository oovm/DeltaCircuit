import DeltaCircuitAlgebraicComplexity.ValiantWireBlockWeave

/-! Alternating block orientations need no common direction. The same
rectangular bound applies after pinning and to arbitrary full wire lists. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

def twoRuns (c : Ends E Bool) (L R : Set E) : Prop :=
  ∃ l r, runs c L l ∧ runs c R r

theorem Least.two_blocks (h : Least m o a u v) (S : Finset I) (ne : S.Nonempty)
    (L R : Set E) (apart : Disjoint L R) (side : I → Bool)
    (locality : ∀ i ∉ S, readsBlock (L ∪ R) (a i) (side i))
    (p : Ends E Bool) (cover : ∀ i ∉ S, coversPin p (a i) (side i))
    (pin : ∀ i ∈ S, ∃ b, held (L ∪ R) p (a i) b)
    (directions : ∀ i ∈ S, twoRuns (a i) L R)
    (six : 6 ≤ min (w ^ Fintype.card L) (w ^ Fintype.card R)) :
    181 * min (w ^ Fintype.card L) (w ^ Fintype.card R) +
      150 * max (w ^ Fintype.card L) (w ^ Fintype.card R) ≤ 150 * S.card + 1081 := by
  have h' := h.fiber_pair (test := blockTest L R o.1) S ne side locality p cover pin (by
      intro x y
      rw [blockTest_eq L R apart]
      all_goals by_cases e : x = y <;> simp [e])
    (fun _ => 1) (fun i hi => by
      obtain ⟨l,r,hl,hr⟩ := directions i hi
      exact blockTest_charge L R o.1 (a i) o l r hl hr)
    (by simpa only [Fintype.card_fun,Fintype.card_fin] using six)
  simpa only [Fintype.card_fun,Fintype.card_fin,sum_const,smul_eq_mul,mul_one] using h'

omit [Fintype E] in
theorem blockTest_full (L R : Set E) (apart : Disjoint L R) (b : E → Fin w)
    (x y : BlockWord L R w) :
    (blockTest L R b x y).1 = (blockTest L R b x y).2 ↔ x = y := by
  constructor
  · intro eq
    apply Prod.ext
    · funext i
      simpa [blockTest,writeBlocks,i.property] using congrFun eq i.val
    · funext j
      have off : j.val ∉ L := fun hj => Set.disjoint_left.mp apart hj j.property
      simpa [blockTest,writeBlocks,off,j.property] using congrFun eq j.val
  · rintro rfl
    rfl

theorem full_two_blocks (h : Realizes K a o) (L R : Set E) (apart : Disjoint L R)
    (directions : ∀ i, twoRuns (a i) L R)
    (six : 6 ≤ min (w ^ Fintype.card L) (w ^ Fintype.card R)) :
    181 * min (w ^ Fintype.card L) (w ^ Fintype.card R) +
      150 * max (w ^ Fintype.card L) (w ^ Fintype.card R) ≤ 150 * Fintype.card I + 1081 := by
  have h' := h.cross_bound (blockTest L R o.1) (blockTest_full L R apart o.1)
    (fun _ => 1) (fun i => by
      obtain ⟨l,r,hl,hr⟩ := directions i
      exact blockTest_charge L R o.1 (a i) o l r hl hr)
    (by simpa only [Fintype.card_fun,Fintype.card_fin] using six)
  simpa only [Fintype.card_fun,Fintype.card_fin,sum_const,card_univ,smul_eq_mul,mul_one] using h'

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
