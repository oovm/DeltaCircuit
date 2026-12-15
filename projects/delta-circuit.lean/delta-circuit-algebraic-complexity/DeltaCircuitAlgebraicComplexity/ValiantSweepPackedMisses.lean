import DeltaCircuitAlgebraicComplexity.ValiantSweepPackedScale

/-! A family leaving h slots of capacity free at every edge misses
more than h entire groups. Otherwise add one paid route per missed group. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live EdgeProbe
open scoped Classical

variable {J R T W K : Type} [Field K] [Fintype W] [Fintype J] [Fintype R] [Fintype T]
  {d n p L h : ℕ} {f : J → Ports W d → K} {l : J → J} {a y : W}

theorem active_append (d : ℕ) (cuts : R → Cut) (extra : T → Cut) (i : ℕ) :
    (active d (Sum.elim cuts extra) i).card ≤ (active d cuts i).card + Fintype.card T := by
  have sub : active d (Sum.elim cuts extra) i ⊆
      (active d cuts i).image Sum.inl ∪ (univ : Finset T).image Sum.inr := by
    rintro (k|j) hk
    · exact mem_union_left _ (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2⟩,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le (card_image_le.trans (card_univ.le))))

def missed (g : J → Ports W d → K) (cuts : R → Cut) (b : ℕ) :=
  univ.filter fun i => ∀ k, Unfillable (g i) (cuts k) b

theorem many_missed
    (eq : ∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, f i z)
    (ok : Routed f (mergeWidth p L) n l) (hd : mergeWidth p L ≤ d)
    (pos : 1 ≤ L) (wide : 13 ≤ Fintype.card W) (room : 2^L ≤ Fintype.card W)
    (few : Fintype.card J ≤ Fintype.card W ^ p) (cap : Fintype.card J*n ≤ Fintype.card W ^ p)
    (cuts : R → Cut) (large : ∀ k, Route d (mergeWidth p L) (cuts k))
    (slack : ∀ i, (active d cuts i).card + h ≤ L) :
    h < (missed (original f l) cuts (Fintype.card W ^ p)).card := by
  let S := missed (original f l) cuts (Fintype.card W ^ p)
  by_contra! small
  choose extra route under using fun i : ↥S => route_used ok i.val
  have sparse (i : ℕ) : (active d (Sum.elim cuts extra) i).card ≤ L := by
    apply (active_append d cuts extra i).trans
    rw [Fintype.card_coe]
    exact (Nat.add_le_add_left small _).trans (slack i)
  have all (k) : Route d (mergeWidth p L) (Sum.elim cuts extra k) := by
    cases k with
    | inl k => exact large k
    | inr k => exact route k
  obtain ⟨j,resist⟩ := congested_routes eq ok hd pos wide room few cap _ all sparse
  have hj : j ∈ S := mem_filter.mpr ⟨mem_univ _, fun k => resist (.inl k)⟩
  let i : ↥S := ⟨j,hj⟩
  obtain ⟨H,cost,same⟩ := off_pick (under i)
  have le := (Nat.mul_le_mul_right n (card_le_univ (routeFiber l j.val))).trans cap
  exact off_read (read_raise cost le) same (resist (.inr i))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
