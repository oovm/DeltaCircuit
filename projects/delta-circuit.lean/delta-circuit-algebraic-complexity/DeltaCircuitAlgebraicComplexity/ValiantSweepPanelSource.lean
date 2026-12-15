import DeltaCircuitAlgebraicComplexity.ValiantSweepPanelTree

/-! Every group may choose its own wide native cut. Compare all of
them with completions on a single direction chosen after the grouping. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J Q K : Type} [Field K] [Fintype Q] [Fintype J] {d m r n : ℕ}
  {f : J → Ports Q d → K} {c : Side} {a b : Q}

theorem common_completion_bound
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, f i z)
    (native : ∀ i, ∃ e, m ≤ (boundary e d).card ∧ Readable e r (f i))
    (root : c 0 = true) (wide : m ≤ (boundary c d).card) (hd : m ≤ d)
    (low : ∀ i, ¬ Unfillable (f i) c n) :
    Fintype.card Q ^ m ≤ Fintype.card J * (n + twoCost r n) := by
  have pick (i) : ∃ h, Readable c n h ∧ ∀ z, Off z → h z = f i z := by
    have miss := low i
    unfold Unfillable Expensive at miss
    push Not at miss
    obtain ⟨h,off,k,rep,cap⟩ := miss
    exact ⟨h,⟨k,cap,rep⟩,off⟩
  choose H cost same using pick
  let A := fun i => changed (f i) (H i)
  have cnt (i) : (A i).card ≤ twoCost r n * Fintype.card Q ^ (d-m) := by
    obtain ⟨e,large,j,le,hj⟩ := native i
    obtain ⟨k,lt,hk⟩ := cost i
    exact (two_cut_disagreement a (same i) root wide large hj hk).trans
      (Nat.mul_le_mul_right _ (twoCost_mono le lt))
  let G := fun z => ∑ i, H i z
  have off (z) (bad : Off z) : G z = 0 := by
    unfold G
    rw [sum_congr rfl (fun i _ => same i z bad),← eq,diagonal_input,ite_eq_right bad]
  have cover : (univ : Finset (PathWord Q d)) ⊆ live line G ∪ univ.biUnion A := by
    intro x _
    by_cases hit : ∃ i, f i (line x) ≠ H i (line x)
    · obtain ⟨i,hi⟩ := hit
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
    push Not at hit
    apply mem_union_left
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change (∑ i, H i (line x)) ≠ 0
    rw [← sum_congr rfl (fun i _ => hit i),← eq,diagonal_input,
      ite_eq_left (show (line x).1 = (line x).2 from rfl)]
    exact one_ne_zero
  obtain ⟨k,le,rep⟩ := read_total cost
  have one := (one_diagonal a root wide rep off).trans (Nat.mul_le_mul_right _ le)
  have many := card_biUnion_le_card_mul univ A _ (fun i _ => cnt i)
  have bound := (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add one many))
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,card_univ,← mul_assoc,← add_mul,← mul_add] at bound
  let _ : Nonempty Q := ⟨a⟩
  apply le_of_mul_le_mul_right _ (pow_pos (Fintype.card_pos (α := Q)) (d-m))
  rw [← pow_add,Nat.add_sub_of_le hd]
  exact bound

theorem common_hard_group
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, f i z)
    (native : ∀ i, ∃ e, m ≤ (boundary e d).card ∧ Readable e r (f i))
    (root : c 0 = true) (wide : m ≤ (boundary c d).card) (hd : m ≤ d)
    (gap : Fintype.card J * (n + twoCost r n) < Fintype.card Q ^ m) :
    ∃ j, Unfillable (f j) c n := by
  by_contra! low
  exact gap.not_ge (common_completion_bound eq native root wide hd low)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
