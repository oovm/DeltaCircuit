import DeltaCircuitAlgebraicComplexity.ValiantWireFacingProjection

/-! Visibility of an entire axis is a limitation as well as a source
of legal operations. A cheap residual requires a genuinely mixed
outside cut in the very same orientation. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {S : Finset I} {side : I → Bool}

variable {s : E → Bool} {G : Table E K w} {p : ℕ}

def visible (s : E → Bool) (c : Ends E Bool) (b : Bool) :=
  seesCols s c b ∨ seesRows s c b

omit [Fintype E] in
theorem visible.align {c : Ends E Bool} {b : Bool} (h : visible s c b) :
    ∃ r : Bool, ∀ e, c.1 e ≠ c.2 e → (orient s c).1 e = r := by
  rcases h with col|row
  · refine ⟨b,fun e split => ?_⟩
    have val := col e
    cases b <;> cases hs : s e <;> cases l : c.1 e <;> cases r : c.2 e <;>
      simp [orient,hs,l,r] at val split ⊢
  · refine ⟨!b,fun e _ => ?_⟩
    exact row e

theorem aligned_complement (hg : G ∈ outside S o a u v side)
    (pos : 0 < w) (room : m ≤ Fintype.card E)
    (wide : ∀ i ∉ S, m ≤ crossings (a i))
    (aligned : ∀ i ∉ S, ∃ r : Bool, ∀ e,
      (a i).1 e ≠ (a i).2 e → (orient s (a i)).1 e = r) :
    w ^ m ≤ (univ \ S : Finset I).card + cutRank (face s) (agree K - G) := by
  obtain ⟨T,ft,len,real⟩ := complete s hg
  choose r good using fun i : ↥(univ \ S : Finset I) =>
    aligned i (mem_sdiff.mp i.property).2
  rw [← len,← Fintype.card_coe,← Fintype.card_sum]
  apply real.aligned s (Sum.elim r (fun _ => false)) pos
  · rintro (i|t)
    · exact wide i (mem_sdiff.mp i.property).2
    · exact room.trans_eq (width s).symm
  · rintro (i|t) e split
    · exact good i e split
    · simp only [Sum.elim_inr]
      cases hs : s e <;> simp [orient,face,hs]

theorem visible_floor (hg : G ∈ outside S o a u v side)
    (pos : 0 < w) (room : m ≤ Fintype.card E)
    (wide : ∀ i ∉ S, m ≤ crossings (a i))
    (vis : ∀ i ∉ S, visible s (a i) (side i)) :
    w ^ m ≤ (univ \ S : Finset I).card + cutRank (face s) (agree K - G) :=
  aligned_complement hg pos room wide fun i hi => (vis i hi).align

theorem visible_gap (hg : G ∈ outside S o a u v side)
    (pos : 0 < w) (room : m ≤ Fintype.card E)
    (wide : ∀ i ∉ S, m ≤ crossings (a i))
    (small : Fintype.card I < w^m) (vis : ∀ i ∉ S, visible s (a i) (side i)) :
    S.card < cutRank (face s) (agree K - G) := by
  have bound := visible_floor hg pos room wide vis
  have total := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at total
  omega

theorem mixed_outside (hg : G ∈ outside S o a u v side)
    (pos : 0 < w) (room : p ≤ Fintype.card E) (small : Fintype.card I < w^p)
    (low : cutRank (face s) (agree K - G) ≤ S.card) :
    ∃ i ∉ S, ∀ r : Bool, (∑ e, signAt (orient s (a i)) r e) < (p : ℤ) := by
  by_contra! all
  choose! rev saved using all
  have bound := residual_saving hg univ s rev pos (by rwa [card_univ]) saved
  have total := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at total
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
