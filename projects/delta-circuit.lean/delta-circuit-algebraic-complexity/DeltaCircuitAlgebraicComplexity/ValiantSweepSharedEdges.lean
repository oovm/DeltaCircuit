import DeltaCircuitAlgebraicComplexity.ValiantSweepCrowdedEdges

/-! Assign a cheap wide route to each actual group. The chosen group
shares many distinct boundary edges with at least L other groups each.
The neighbors are not required to be the same on different edges. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live EdgeProbe
open scoped Classical

variable {J W K : Type} [Field K] [Fintype W] [Fintype J]
  {d p L n : ℕ} {f : J → Ports W d → K} {l : J → J} {a y : W}

def sharedCount (p L : ℕ) := 5*p + 2*(1+6*p)*(L-1) + 1

theorem shared_width (p L : ℕ) :
    mergeWidth p L + 1 = sharedCount p L + testWidth p L := by
  unfold mergeWidth groupExponent sharedCount testWidth
  ring

def SharedRoutes (f : J → Ports W d → K) (l : J → J) (p L n : ℕ) :=
  ∃ cuts : ↥(occupied l) → Cut, Function.Injective cuts ∧
    (∀ j, Route d (mergeWidth p L) (cuts j) ∧ CheapAt f l n j (cuts j)) ∧
    ∃ j, ∃ E ⊆ boundary (cuts j) d, sharedCount p L ≤ E.card ∧
      ∀ i ∈ E, L ≤ ((active d cuts i).erase j).card

theorem shared_routes
    (eq : ∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, f i z)
    (ok : Routed f (mergeWidth p L) n l) (ex : Exclusive f (mergeWidth p L) n l)
    (hd : mergeWidth p L ≤ d) (pos : 1 ≤ L) (wide : 13 ≤ Fintype.card W)
    (room : 2^L ≤ Fintype.card W) (few : Fintype.card J ≤ Fintype.card W ^ p)
    (cap : Fintype.card J*n ≤ Fintype.card W ^ p) :
    SharedRoutes f l p L n := by
  choose cuts large cheap using route_used ok
  have cover (j) : ∃ k, ¬ Unfillable (original f l j) (cuts k) (Fintype.card W ^ p) := by
    obtain ⟨H,cost,same⟩ := off_pick (cheap j)
    have le := (Nat.mul_le_mul_right n (card_le_univ (routeFiber l j.val))).trans cap
    exact ⟨j,off_read (read_raise cost le) same⟩
  have inj : Function.Injective cuts := by
    intro i j same
    have low := cheap i
    rw [same] at low
    exact Subtype.ext (ex (cuts j) (large j) i.val i.property j.val j.property low (cheap j))
  obtain ⟨j,over⟩ := crowded_cover eq ok hd pos wide pos room few cap cuts large cover
  refine ⟨cuts,inj,fun i => ⟨large i,cheap i⟩,j,crowded d L cuts (cuts j),filter_subset _ _,?_,?_⟩
  · have width := (large j).2
    have split := shared_width p L
    omega
  · intro i hi
    obtain ⟨cross,many⟩ := mem_filter.mp hi
    have mem : j ∈ active d cuts i := mem_filter.mpr ⟨mem_univ _,cross⟩
    rw [card_erase_of_mem mem]
    omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
