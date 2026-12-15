import DeltaCircuitAlgebraicComplexity.ValiantSweepRobustBatch

/-! Test the net outputs of arbitrarily tagged batches. Within a batch
the native directions may differ, including independent transposes on
the common window. Charge the original diagonal changes only once. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J I W K : Type} [Field K] [Fintype W] [Fintype J] [Fintype I] [DecidableEq I]
  {d p L n v r w G : ℕ} {f : J → Ports W d → K} {l : J → J} {a y : W}

theorem batch_scale (wide : 3 ≤ w) (few : G ≤ w^p) :
    w^(2*p) + (w^(2*p) + G*w^(2*p)) ≤ w^(3*p+1) := by
  have pos : 0 < w := by omega
  have a : w^(2*p) ≤ w^(3*p) := Nat.pow_le_pow_right pos (by omega)
  have b : G*w^(2*p) ≤ w^(3*p) := by
    apply (Nat.mul_le_mul_right _ few).trans
    rw [← pow_add,show p+2*p = 3*p by omega]
  rw [pow_succ w (3*p)]
  exact (show _ ≤ w^(3*p)*3 by omega).trans (Nat.mul_le_mul_left _ wide)

def batchTable (g : J → Ports W d → K) (tag : J → I) (i : I) :=
  subtotal g (univ.filter fun j => tag j = i)

theorem batch_witness
    (eq : ∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, f i z)
    (ok : Routed f (mergeWidth p L) n l) (hd : mergeWidth p L ≤ d)
    (pos : 1 ≤ L) (wide : 32+8*2^d ≤ Fintype.card W)
    (few : Fintype.card J ≤ Fintype.card W^p) (cap : Fintype.card J*n ≤ Fintype.card W^p)
    (dir : ↥(occupied l) → Side) (large : ∀ j, Route d (mergeWidth p L) (dir j))
    (paid : ∀ j, ¬ Unfillable (original f l j) (dir j) (Fintype.card W^p))
    (tag : ↥(occupied l) → I)
    (c : Side) (A : I → Finset (Fin d))
    (matchDir : ∀ j, Aligned (A (tag j)) c (dir j)) :
    ∃ B : I → Ports W d → K,
      (∀ z, Off z → ∑ i, B i z = 0) ∧
      Fintype.card W^d < 2*(live line (fun z => ∑ i, B i z)).card ∧
      (∀ i z, Off z → B i z = batchTable (original f l) tag i z) ∧
      ∀ i, WindowLow (A i) c (Fintype.card W^(2*p)) (B i) := by
  choose H cost same using fun j => off_pick (paid j)
  let w := Fintype.card W
  have wp : 0 < w := by unfold w; omega
  have all (z) : ∑ i, batchTable H tag i z = ∑ j, H j z :=
    sum_fiberwise univ tag (fun j => H j z)
  have quiet (z) (bad : Off z) : ∑ i, batchTable H tag i z = 0 := by
    rw [all,sum_congr rfl (fun j _ => same j z bad),fiber_sum,← eq,diagonal_input,ite_eq_right bad]
  have rich : w^d < 2*(live line (fun z => ∑ i, batchTable H tag i z)).card := by
    simp only [all]
    have lower := routed_support eq ok cap dir large H cost same
    have loss := Nat.mul_lt_mul_of_pos_right (packed_loss pos (by omega) few cap)
      (pow_pos wp (d-mergeWidth p L))
    rw [← pow_add,Nat.add_sub_of_le hd,mul_assoc 2] at loss
    unfold w at *
    omega
  have agree (i z) (bad : Off z) : batchTable H tag i z =
      batchTable (original f l) tag i z := sum_congr rfl fun j _ => same j z bad
  have native (i) : WindowLow (A i) c (w^(2*p)) (batchTable H tag i) := by
    let S := univ.filter fun j => tag j = i
    have part (j) (hj : j ∈ S) : WindowLow (A i) c (w^p) (H j) := by
      have align := matchDir j
      rw [(mem_filter.mp hj).2] at align
      exact aligned_low align (cost j)
    obtain ⟨t,le,rep⟩ := WindowLow.sum S part
    have lim : S.card*w^p ≤ w^(2*p) := by
      rw [two_mul,pow_add]
      exact Nat.mul_le_mul_right _ ((card_le_univ S).trans ((occupied_le l).trans few))
    exact ⟨t,le.trans (Nat.mul_le_mul_left _ lim),rep⟩
  exact ⟨batchTable H tag,quiet,rich,agree,native⟩

theorem routed_errors
    (eq : ∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, f i z)
    (ok : Routed f (mergeWidth p L) n l) (hd : mergeWidth p L ≤ d)
    (pos : 1 ≤ L) (wide : 32+8*2^d ≤ Fintype.card W)
    (few : Fintype.card J ≤ Fintype.card W^p) (cap : Fintype.card J*n ≤ Fintype.card W^p)
    (dir : ↥(occupied l) → Side) (large : ∀ j, Route d (mergeWidth p L) (dir j))
    (paid : ∀ j, ¬ Unfillable (original f l j) (dir j) (Fintype.card W^p))
    (tag : ↥(occupied l) → I) (count : Fintype.card I ≤ Fintype.card W^p)
    (c : Side) (A : I → Finset (Fin d))
    (matchDir : ∀ j, Aligned (A (tag j)) c (dir j))
    (cross : ∀ i, A i ⊆ across d c) (sz : ∀ i, (A i).card = v)
    (size : 4*(3*p+1)+2+r ≤ v) :
    ∃ i j, i ≠ j ∧
      RobustBatch A c (Fintype.card W^(2*p)) (3*p+1) v r (batchTable (original f l) tag i) ∧
      RobustBatch A c (Fintype.card W^(2*p)) (3*p+1) v r (batchTable (original f l) tag j) := by
  obtain ⟨_,quiet,rich,agree,native⟩ :=
    batch_witness eq ok hd pos wide few cap dir large paid tag c A matchDir
  exact robust_batches quiet rich agree native cross sz (batch_scale (by omega) count)
    (count.trans (Nat.pow_le_pow_right (by omega : 0 < Fintype.card W) (by omega))) wide size

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
