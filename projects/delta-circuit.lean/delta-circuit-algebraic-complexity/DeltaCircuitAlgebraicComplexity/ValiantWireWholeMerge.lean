import DeltaCircuitAlgebraicComplexity.ValiantWireTransferBudget

/-! Whole cut groups cannot merge even into a previously unused cut.
A quantitative version compares each group's unselected part to the
number of selected terms coming from other cuts. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}
  {cost : Ends E Bool → ℕ}

variable {d : Ends E Bool} {S : Finset I}

def Linked (a : I → Ends E Bool) (S : Finset I) : Prop :=
  ∀ i ∈ S, ∀ j, a j = a i → j ∈ S

def Diverse (a : I → Ends E Bool) (S : Finset I) : Prop :=
  ∃ i ∈ S, ∃ j ∈ S, a j ≠ a i

omit [Fintype I] in
theorem Diverse.missing (mix : Diverse a S) (c : Ends E Bool) :
    removed a S c < S.card := by
  obtain ⟨i,hi,j,hj,ne⟩ := mix
  apply card_lt_card
  refine ⟨filter_subset _ _,fun sub => ne ?_⟩
  exact (mem_filter.mp (sub hj)).2.trans (mem_filter.mp (sub hi)).2.symm

theorem Linked.no_rest (whole : Linked a S) (c : Ends E Bool)
    (hit : 0 < removed a S c) : retained a S c = 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp hit
  obtain ⟨mem,eq⟩ := mem_filter.mp hi
  apply Nat.sub_eq_zero_of_le
  apply card_le_card
  intro j hj
  have same : a j = c := by simpa using hj
  exact mem_filter.mpr ⟨whole i mem j (same.trans eq.symm),same⟩

theorem Concentrated.merge_gap (h : Concentrated m o a u v)
    (wide : m ≤ crossings d) (ne : S.Nonempty)
    (gap : ∀ e, 0 < removed a S e →
      2 * retained a S e + removed a S e < 2 * retained a S d + S.card)
    (side : I → Bool) {G : Table E K w} (mem : G ∈ outside S o a u v side) :
    S.card < cutRank d (agree K - G) := by
  by_contra! small
  obtain ⟨e,hit,le⟩ := h.large_donor wide ne side mem small
  exact (gap e hit).not_ge le

theorem Concentrated.whole_gap (h : Concentrated m o a u v)
    (wide : m ≤ crossings d) (whole : Linked a S) (mix : Diverse a S)
    (side : I → Bool) {G : Table E K w} (mem : G ∈ outside S o a u v side) :
    S.card < cutRank d (agree K - G) := by
  have missing := mix.missing
  obtain ⟨i,hi,_⟩ := mix
  refine h.merge_gap wide ⟨i,hi⟩ (fun e hit => ?_) side mem
  have lt := missing e
  rw [whole.no_rest e hit]
  omega

def MergeAt (m : ℕ) (o : Input E w) (a : I → Ends E Bool) (u v : I → Table E K w) : Prop :=
  ∃ (d : Ends E Bool) (S : Finset I) (side : I → Bool) (G : Table E K w),
    m ≤ crossings d ∧ S.Nonempty ∧ G ∈ outside S o a u v side ∧
    cutRank d (agree K - G) ≤ S.card ∧
    ∀ e, 0 < removed a S e →
      2 * retained a S e + removed a S e < 2 * retained a S d + S.card

def ForcedMerge (K E : Type) [Field K] [Fintype E] (m w p : ℕ) (o : Input E w) : Prop :=
  ∀ (I : Type) [Fintype I] (a : I → Ends E Bool) (u v : I → Table E K w),
    Fintype.card I < w^p → Concentrated m o a u v → MergeAt m o a u v

theorem merge_first_two (K : Type) [Field K]
    (force : ∀ N : ℕ, ∃ k ≥ N, ∃ m w t, FitsBoth k m w t ∧
      ∃ o : Input (Fin (wireCount m)) w, ForcedMerge K (Fin (wireCount m)) m w (8*k+1) o) :
    VF K ⊂ VBP K ∧ VBP K ⊂ VP K := by
  apply FiniteObstructions.first_two
  intro N
  obtain ⟨k,hk,m,w,t,fit,o,forced⟩ := force N
  refine ⟨k,hk,m,w,t,fit,?_⟩
  rintro ⟨b,small,sum⟩
  obtain ⟨J,fJ,c,U,V,le,opt⟩ := choose_concentrated sum o
  obtain ⟨d,S,side,G,wide,ne,mem,low,gap⟩ := forced J c U V (le.trans_lt small) opt
  exact (opt.merge_gap wide ne gap side mem).not_ge low

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
