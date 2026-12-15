import DeltaCircuitAlgebraicComplexity.ValiantSweepLeakScale

/-! Pick a fixed pair only after each batch has cancelled internally.
The high-contact graph then has a component for which every sparse
menu misses a group, even if the menu knows the entire component. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live EdgeProbe
open scoped Classical

variable {J I W K : Type} [Field K] [Fintype W] [Fintype J] [Fintype I] [DecidableEq I]
  {d p L n N : ℕ} {f : J → Ports W d → K} {l : J → J} {a y : W}

def netContact (f : J → Ports W d → K) (tag : J → I) (i j : J) :=
  (common f i j).filter fun z =>
    subtotal f (univ.filter fun k => tag k = tag i) z ≠ 0 ∧
    subtotal f (univ.filter fun k => tag k = tag j) z ≠ 0

theorem contact_count (quiet : ∀ z, Off z → ∑ i, f i z = 0) (tag : J → I)
    (rare : ∀ i j, tag i ≠ tag j → (netContact f tag i j).card ≤ N) :
    (∑ k, (wrongEntries (subtotal f (univ.filter fun i => tag i = k))).card) ≤
      Fintype.card J ^ 2 * N := by
  let S := fun k => univ.filter fun i => tag i = k
  let U := fun i => (univ.filter fun j => tag i ≠ tag j).biUnion (netContact f tag i)
  have limit (i) : (U i).card ≤ Fintype.card J * N := by
    apply (card_biUnion_le_card_mul _ _ N (fun j hj => rare i j (mem_filter.mp hj).2)).trans
    exact Nat.mul_le_mul_right _ (card_le_univ _)
  have sub (k) : wrongEntries (subtotal f (S k)) ⊆ (S k).biUnion U := by
    intro z hz
    obtain ⟨bad,nz⟩ := (mem_filter.mp hz).2
    have zero : ∑ r, subtotal f (S r) z = 0 :=
      (sum_fiberwise univ tag (fun i => f i z)).trans (quiet z bad)
    have other : ∃ r, r ≠ k ∧ subtotal f (S r) z ≠ 0 := by
      by_contra! no
      rw [sum_eq_single k (fun r _ ne => no r ne) (by simp)] at zero
      exact nz zero
    obtain ⟨r,ne,live⟩ := other
    obtain ⟨i,hi,hit⟩ := exists_ne_zero_of_sum_ne_zero nz
    obtain ⟨j,hj,met⟩ := exists_ne_zero_of_sum_ne_zero live
    have ei := (mem_filter.mp hi).2
    have ej := (mem_filter.mp hj).2
    have diff : tag i ≠ tag j := by rw [ei,ej]; exact ne.symm
    refine mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,diff⟩,?_⟩⟩
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_univ _,bad,hit,met⟩,?_⟩
    rw [ei,ej]
    exact ⟨nz,live⟩
  have bound := sum_le_sum (s := univ) fun k _ =>
    (card_le_card (sub k)).trans ((card_biUnion_le (s := S k) (t := U)).trans
      (sum_le_sum fun i _ => limit i))
  unfold S at bound
  rw [sum_fiberwise,sum_const,card_univ,smul_eq_mul,← mul_assoc,← sq] at bound
  exact bound

theorem net_pair
    (eq : ∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, f i z)
    (ok : Routed f (mergeWidth p L) n l) (hd : mergeWidth p L ≤ d)
    (pos : 1 ≤ L) (wide : 13 ≤ Fintype.card W) (room : 2^L ≤ Fintype.card W)
    (few : Fintype.card J ≤ Fintype.card W ^ p) (cap : Fintype.card J*n ≤ Fintype.card W ^ p)
    (tag : ↥(occupied l) → I)
    (low : ∀ k, LocalCover (original f l) (univ.filter fun i => tag i = k)
      (mergeWidth p L) (Fintype.card W^p) L) :
    ∃ i j, tag i ≠ tag j ∧ Fintype.card W^d < (netContact (original f l) tag i j).card := by
  have quiet (z) (bad : Off z) : ∑ i, original f l i z = 0 := by
    rw [fiber_sum,← eq,diagonal_input,ite_eq_right bad]
  by_contra! rare
  exact (cross_batch_leak eq ok hd pos wide room few cap tag low).not_ge
    ((contact_count quiet tag rare).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ((occupied_le l).trans few) _)))

theorem hard_cluster
    (eq : ∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, f i z)
    (ok : Routed f (mergeWidth p L) n l) (hd : mergeWidth p L ≤ d)
    (pos : 1 ≤ L) (wide : 13 ≤ Fintype.card W) (room : 2^L ≤ Fintype.card W)
    (few : Fintype.card J ≤ Fintype.card W ^ p) (cap : Fintype.card J*n ≤ Fintype.card W ^ p) :
    ∃ i, ¬ LocalCover (original f l) (cluster (original f l) (Fintype.card W^d) i)
      (mergeWidth p L) (Fintype.card W^p) L := by
  let g := original f l
  let tag := cluster g (Fintype.card W^d)
  by_contra! all
  have low (S) : LocalCover g (univ.filter fun i => tag i = S)
      (mergeWidth p L) (Fintype.card W^p) L := by
    by_cases hit : ∃ i, tag i = S
    · obtain ⟨i,rfl⟩ := hit
      obtain ⟨R,iR,cuts,large,load,cheap⟩ := all i
      refine ⟨R,iR,cuts,large,load,fun j hj => cheap j ?_⟩
      change j ∈ tag i
      rw [← (mem_filter.mp hj).2]
      exact mem_filter.mpr ⟨mem_univ _,.refl⟩
    · exact ⟨Empty,inferInstance,Empty.elim,fun k => k.elim,by simp [active],
        fun i hi => (hit ⟨i,(mem_filter.mp hi).2⟩).elim⟩
  obtain ⟨i,j,diff,many⟩ := net_pair eq ok hd pos wide room few cap tag low
  exact diff (frequent_same (many.trans_le (card_filter_le _ _)))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
