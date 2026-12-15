import DeltaCircuitAlgebraicComplexity.ValiantSweepMergePartition

/-! Count changes against the original diagonal, not the last set of
representatives. The sum of fiber sizes charges each atom only once. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J Q K : Type} [Fintype J] [Field K] [Fintype Q] {d m n b : ℕ}
  {f : J → Ports Q d → K} {l : J → J} {c : Side} {a y : Q}

def original (f : J → Ports Q d → K) (l : J → J) (i : ↥(occupied l)) :=
  subtotal f (routeFiber l i.val)

omit [Fintype Q] in
theorem fiber_sum (f : J → Ports Q d → K) (l : J → J) (z) :
    ∑ i, original f l i z = ∑ i, f i z := by
  unfold original routeFiber
  rw [sum_coe_sort (occupied l) (fun j => subtotal f (univ.filter fun i => l i = j) z)]
  exact sum_fiberwise_of_maps_to (fun i hi => mem_image.mpr ⟨i,hi,rfl⟩) (fun i => f i z)

theorem fiber_card (l : J → J) :
    ∑ i : ↥(occupied l), (routeFiber l i.val).card = Fintype.card J := by
  rw [sum_coe_sort (occupied l) (fun j => (routeFiber l j).card)]
  have h := sum_fiberwise_of_maps_to (s := univ) (t := occupied l) (g := l)
    (fun i hi => mem_image.mpr ⟨i,hi,rfl⟩) (fun _ => (1 : ℕ))
  simpa only [sum_const,smul_eq_mul,mul_one,card_univ,routeFiber] using h

theorem occupied_le (l : J → J) : Fintype.card ↥(occupied l) ≤ Fintype.card J := by
  rw [Fintype.card_coe]
  exact card_image_le.trans (by rw [card_univ])

theorem charged_changes (x : Q) (ok : Routed f m n l) (new : Route d m c)
    (i : ↥(occupied l)) {U : Ports Q d → K}
    (same : ∀ z, Off z → U z = original f l i z) (cost : Readable c b U)
    (big : Fintype.card J * n ≤ b) :
    (changed (original f l i) U).card ≤
      ((routeFiber l i.val).card * 2) * (twoCost (Fintype.card J*n) b * Fintype.card Q^(d-m)) := by
  obtain ⟨e,g,large,⟨r,lr,cr⟩,og,err⟩ := ok i.val i.property
  obtain ⟨s,ls,cs⟩ := cost
  have cap := Nat.mul_le_mul_right n (card_le_univ (routeFiber l i.val))
  have off (z) (hz : Off z) : U z = g z := (same z hz).trans (og z hz).symm
  have cnt := two_cut_disagreement x off new.1 new.2 large.2 cr cs
  have step := cnt.trans (Nat.mul_le_mul_right _ (twoCost_mono (lr.trans cap) ls))
  have first := err.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_right (Fintype.card Q^(d-m)) (twoCost_mono le_rfl big))))
  apply (change_triangle _ g _).trans ((Nat.add_le_add first step).trans _)
  rw [← mul_assoc,← Nat.succ_mul]
  apply Nat.mul_le_mul_right
  have := card_pos.mpr (routeFiber_nonempty i.property)
  omega

theorem routed_hard
    (eq : ∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, f i z)
    (ok : Routed f m n l) (new : Route d m c) (hd : m ≤ d) (big : Fintype.card J * n ≤ b)
    (gap : Fintype.card J * (b + 2*twoCost (Fintype.card J*n) b) < Fintype.card Q^m) :
    ∃ i, Unfillable (original f l i) c b := by
  by_contra! low
  have pick (i) : ∃ h, Readable c b h ∧ ∀ z, Off z → h z = original f l i z := by
    have miss := low i
    unfold Unfillable Expensive at miss
    push Not at miss
    obtain ⟨h,off,k,rep,cap⟩ := miss
    exact ⟨h,⟨k,cap,rep⟩,off⟩
  choose H cost same using pick
  let A := fun i => changed (original f l i) (H i)
  let G := fun z => ∑ i, H i z
  have off (z) (bad : Off z) : G z = 0 := by
    unfold G
    rw [sum_congr rfl (fun i _ => same i z bad),fiber_sum,← eq,diagonal_input,ite_eq_right bad]
  have cover : (univ : Finset (PathWord Q d)) ⊆ live line G ∪ univ.biUnion A := by
    intro x _
    by_cases hit : ∃ i, original f l i (line x) ≠ H i (line x)
    · obtain ⟨i,hi⟩ := hit
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
    push Not at hit
    apply mem_union_left
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change (∑ i, H i (line x)) ≠ 0
    rw [← sum_congr rfl (fun i _ => hit i),fiber_sum,← eq,diagonal_input,
      ite_eq_left (show (line x).1 = (line x).2 from rfl)]
    exact one_ne_zero
  obtain ⟨k,le,rep⟩ := read_total cost
  have one := (one_diagonal a new.1 new.2 rep off).trans (Nat.mul_le_mul_right _
    (le.trans (Nat.mul_le_mul_right _ (occupied_le l))))
  have many := (card_biUnion_le (s := univ) (t := A)).trans
    (sum_le_sum fun i _ => charged_changes a ok new i (same i) (cost i) big)
  rw [← sum_mul,← sum_mul,fiber_card] at many
  have bound := (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add one many))
  rw [card_univ,Fintype.card_fun,Fintype.card_fin] at bound
  let _ : Nonempty Q := ⟨a⟩
  have lim := Nat.mul_lt_mul_of_pos_right gap (pow_pos (Fintype.card_pos (α := Q)) (d-m))
  rw [← pow_add,Nat.add_sub_of_le hd] at lim
  apply lim.not_ge
  exact bound.trans (by ring_nf; exact le_rfl)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
