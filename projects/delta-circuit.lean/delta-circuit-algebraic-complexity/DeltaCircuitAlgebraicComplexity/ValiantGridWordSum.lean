import DeltaCircuitAlgebraicComplexity.ValiantGridEraseWord

/-! Keep the original supplies indexed throughout elimination. A step removes
only occurrences still present, even when the deficient groups overlap. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
variable {d N : ℕ} {A I K : Type} [Field K] [Fintype A] [Fintype I] [DecidableEq I]
  {z : I → Format (Arena d) K} {s : Finset (Fin d)} {t : Finset I}

def WordSum (A : Type) [Fintype A] (z : I → Format (Arena d) K) (s : Finset (Fin d))
    (t : Finset I) : Prop :=
  ∃ f : I → Tensor (Arena d) A K, (∑ a ∈ t, f a) = wordTarget K A s ∧
    ∀ a, Locally (z a) (box (f a))

omit [DecidableEq I] in
theorem FromFamily.words (src : FromFamily (copies (fullBlock d K) N) z) :
    ∃ (Q : Type) (_ : Fintype Q), Fintype.card Q = 2^N ∧
      WordSum Q z Finset.univ Finset.univ := by
  let y := copies (fullBlock d K) N
  let := y.finite
  obtain ⟨Q,fq,u,card,eq⟩ := word_power K d N
  obtain ⟨f,sum,loc⟩ := src
  refine ⟨Q,fq,card,fun a => evaluateAt u (f a),?_,fun a =>
    (loc a).comp (evaluate_local u (f a))⟩
  rw [← eq,← sum]
  funext x
  simp only [Finset.sum_apply,evaluateAt]

omit [Fintype I] in
theorem WordSum.erase (src : WordSum A z s t) {i : Fin d} (mem : i ∈ s) (g : Finset I)
    (low : (∑ a ∈ g, levelRank (isolateTip i) 1 (z a)) < Fintype.card A) :
    WordSum A z (s.erase i) (t \ g) := by
  obtain ⟨f,sum,loc⟩ := src
  let u := t ∩ g
  have sub : u ⊆ t := Finset.inter_subset_left
  have small := (Finset.sum_le_sum_of_subset (show u ⊆ g from Finset.inter_subset_right)
    (f := fun a => levelRank (isolateTip i) 1 (z a))).trans_lt low
  let y := box (wordTarget K A s)
  have rank := group_rank (y := y) f loc (isolateTip i) 1 u
  have bound : levelRank (isolateTip i) 1 (box (∑ a ∈ u, f a)) < Fintype.card A :=
    rank.trans_lt small
  obtain ⟨v,b,vb,kill⟩ := erase_low i (∑ a ∈ u, f a) bound
  refine ⟨fun a => eraseWord i v b (f a),?_,fun a => (loc a).comp (erase_local i v b _)⟩
  have eq : t \ g = t \ u := by ext a; simp [u]
  rw [eq,← erase_target s mem v b vb,← sum,erase_sum,← Finset.sum_sdiff sub]
  rw [erase_sum] at kill
  rw [kill,add_zero]

def survivors (g : Fin d → Finset I) (s : Finset (Fin d)) : Finset I :=
  Finset.univ.filter fun a => ∀ i ∈ s, a ∉ g i

theorem FromFamily.erase_many (src : FromFamily (copies (fullBlock d K) N) z)
    (g : Fin d → Finset I) (s : Finset (Fin d))
    (low : ∀ i ∈ s, (∑ a ∈ g i, levelRank (isolateTip i) 1 (z a)) < 2^N) :
    ∃ (Q : Type) (_ : Fintype Q), Fintype.card Q = 2^N ∧
      WordSum Q z sᶜ (survivors g s) := by
  obtain ⟨Q,fq,card,start⟩ := src.words
  refine ⟨Q,fq,card,?_⟩
  induction s using Finset.induction_on with
  | empty => simpa [survivors] using start
  | @insert i s hi ih =>
    have prev := ih (fun j hj => low j (Finset.mem_insert_of_mem hj))
    have sub : (insert i s)ᶜ = sᶜ.erase i := by ext a; simp
    have rest : survivors g (insert i s) = survivors g s \ g i := by
      ext a
      simp [survivors,and_comm]
    rw [sub,rest]
    exact prev.erase (Finset.mem_compl.mpr hi) (g i)
      ((low i (Finset.mem_insert_self _ _)).trans_eq card.symm)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
