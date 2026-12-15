import DeltaCircuitAlgebraicComplexity.ValiantSweepPanelScale

/-! A class is indexed by its entire predicate of legal cuts. Each
of the two conclusions applies to the subtotal, after cancellation. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live ChoiceTree
open scoped Classical

variable {Q K : Type} [Field K] [Fintype Q] {d p h t L m : ℕ} {a b : Q}
  {f : Atom d t → Ports Q d → K} {c : Side}

def blockTypes (d t : ℕ) : Finset (Side → Prop) := univ.image (@Fits d t)

def blockSum (f : Atom d t → Ports Q d → K) (j : ↥(blockTypes d t)) :=
  subtotal f (univ.filter fun i => Fits i = j.val)

theorem block_types_count (d t : ℕ) : Fintype.card ↥(blockTypes d t) ≤ Fintype.card (Atom d t) := by
  rw [Fintype.card_coe]
  exact card_image_le.trans (by rw [card_univ])

omit [Fintype Q] in
theorem block_sum_eq (f : Atom d t → Ports Q d → K) (z) :
    ∑ j, blockSum f j z = ∑ i, f i z := by
  unfold blockSum
  rw [sum_coe_sort (blockTypes d t) (fun j => subtotal f (univ.filter fun i => Fits i = j) z)]
  exact sum_fiberwise_of_maps_to (fun i hi => mem_image.mpr ⟨i,hi,rfl⟩) (fun i => f i z)

omit [Fintype Q] in
theorem block_read (pure : Pure f) (j : ↥(blockTypes d t)) {u : Side} (ok : j.val u) :
    Readable u (Fintype.card (Atom d t)) (blockSum f j) := by
  let S := univ.filter fun i : Atom d t => Fits i = j.val
  have low (i) (hi : i ∈ S) : Readable u 1 (f i) := by
    have fit : Fits i u := by rw [(mem_filter.mp hi).2]; exact ok
    exact ⟨1,le_rfl,pure i u fit⟩
  exact read_raise (read_batch S low) (by rw [mul_one]; exact card_le_univ S)

theorem block_far (x : Q) (pure : Pure f) (few : Fintype.card (Atom d t) ≤ Fintype.card Q ^ p)
    {j : ↥(blockTypes d t)} (hard : Unfillable (blockSum f j) c (Fintype.card Q ^ (p+h))) :
    ∀ u, j.val u → h < transfer d c u := by
  intro u ok
  obtain ⟨i,_,hi⟩ := mem_image.mp j.property
  have fit : Fits i u := by rw [hi]; exact ok
  apply lt_of_not_ge
  intro near
  obtain ⟨r,le,cost⟩ := block_near x pure i fit near
  have sum : blockSum f j = subtotal f (sameBlock i) := by rw [blockSum,sameBlock,hi]
  rw [sum] at hard
  apply ((unfillable_both hard).1 r cost).not_ge
  rw [pow_add]
  exact le.trans (Nat.mul_le_mul_right _ few)

def panelWidth (p h L : ℕ) := p*5 + groupExponent p (p+h) L*2 + 1

def GroupPair (f : Atom d t → Ports Q d → K) (c : Side) (p h L : ℕ) : Prop :=
  let w := Fintype.card Q
  ∃ j : ↥(blockTypes d t), Unfillable (blockSum f j) c (w ^ groupExponent p (p+h) L) ∧
    ∀ T : ChoiceTree, T.leaves ≤ L → accepts j.val T →
      ∃ k : ↥(blockTypes d t), k.val ≠ j.val ∧ ∀ v, directions c T v →
        Unfillable (blockSum f k) v (w^(p+h)) ∧ ∀ u, k.val u → h < transfer d v u

theorem distinct_groups (pure : Pure f)
    (eq : ∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, f i z)
    (wide : 13 ≤ Fintype.card Q) (few : Fintype.card (Atom d t) ≤ Fintype.card Q ^ p)
    (long : 2^panelWidth p h L < 2*(d+1)) (hd : panelWidth p h L ≤ d)
    (root : c 0 = true) (large : panelWidth p h L ≤ (boundary c d).card) :
    GroupPair f c p h L := by
  obtain ⟨e,good,_⟩ := oriented t long
  have native (i : ↥(blockTypes d t)) :
      ∃ v, panelWidth p h L ≤ (boundary v d).card ∧ Readable v (Fintype.card Q^p) (blockSum f i) := by
    obtain ⟨j,_,hj⟩ := mem_image.mp i.property
    refine ⟨e j.1,?_,read_raise (block_read pure i ?_) few⟩
    · rw [← across_card]; exact (good j.1).2
    · rw [← hj]; exact (good j.1).1
  have small := (block_types_count d t).trans few
  have total (z) := (eq z).trans (block_sum_eq f z).symm
  obtain ⟨j,hard⟩ := common_hard_group total native root large hd
    (common_gap wide small (groupExponent p (p+h) L))
  refine ⟨j,hard,fun T size ok => ?_⟩
  have quiet (z) (bad : Off z) : ∑ i, blockSum f i z = 0 := by
    rw [← total,diagonal_input,ite_eq_right bad]
  have low := accepts_mono ok (fun u hu => read_raise (block_read pure j hu) few)
  have cap := group_power wide small (p+h) T size
  obtain ⟨k,ne,all⟩ := group_partner (n := Fintype.card Q^(p+h)) (j := j) a quiet low
    (fun g off r cost => cap.trans_lt (hard g off r cost))
  exact ⟨k,fun same => ne (Subtype.ext same),fun v hv => ⟨all v hv,block_far a pure few (all v hv)⟩⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
