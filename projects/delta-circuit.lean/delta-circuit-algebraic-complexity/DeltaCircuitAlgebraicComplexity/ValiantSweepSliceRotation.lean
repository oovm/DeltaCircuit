import DeltaCircuitAlgebraicComplexity.ValiantSweepSliceChoice

/-! If every batch except a designated centre can be explained cheaply
using its own endpoint spaces, the actual spans at a single joint
must use more than the reserved dimension. This counts no repeated
directions and allows different decompositions for different batches. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {W X J I K : Type} [Field K] [Fintype W] [Fintype X] [Fintype J] [Fintype I]
  {d p n L r m b : ℕ} {f : J → Ports W d → K} {l : J → J} {a y : W}
  {c : Side} {A : I → Finset (Fin d)} {F : I → Ports W d → K}

theorem rotation_peak {s : ℕ} {centre : I} (test : SliceChallenge F c b s centre)
    (V : I → Pin d → Submodule K (W → K))
    (cheap : ∀ i, i ≠ centre → ¬ SliceLower (F i) c b (V i)) :
    ∃ a, Fintype.card W < s + jointDim (pool V (univ.erase centre)) a := by
  by_contra! cap
  obtain ⟨i,ne,hard⟩ := test _ cap
  have mem : i ∈ (univ : Finset I).erase centre := mem_erase.mpr ⟨ne,mem_univ _⟩
  exact cheap i ne (hard.restrict fun j => le_sup (f := fun u => V u j) mem)

def AllSelections (X : Type) [Fintype X] (g : J → Ports W d → K) (m p : ℕ) : Prop :=
  ∀ (P : Pin d → Interpolator W K) (e : Fin d → X ↪ W), ApartPins P →
    (∀ z, Clear P (liftPorts e z)) → SliceLaw P e g m p

theorem slice_batches [DecidableEq I] {g : J → Ports W d → K}
    (law : AllSelections X g m p)
    (dir : J → Side) (large : ∀ j, Route d m (dir j))
    (paid : ∀ j, ¬ Unfillable (g j) (dir j) (Fintype.card W^p))
    (tag : J → I) (count : Fintype.card I ≤ Fintype.card W^p)
    (align : ∀ j, Aligned (A (tag j)) c (dir j))
    (cross : ∀ i, A i ⊆ across d c) (sz : ∀ i, errorWidth (p+1) r ≤ (A i).card)
    (centre : I) :
    SliceChallenge (batchTable g tag) c (Fintype.card X^(2*(p+1))) (Fintype.card X) centre := by
  intro U room
  obtain ⟨P,e,apart,good,clear⟩ := plan_exists (X := X) U room
  have test := law P e apart clear dir large paid I tag count c A r align cross sz
  obtain ⟨i,ne,_,lower⟩ := slice_opponent (F := batchTable g tag) apart good clear test
    centre (cross centre) (sz centre)
  exact ⟨i,ne,lower⟩

theorem slice_singles (law : AllSelections X (original f l) m p)
    (ok : Routed f m n l) (room : 2*errorWidth (p+1) r ≤ m)
    (few : Fintype.card J ≤ Fintype.card W^p) (cap : Fintype.card J*n ≤ Fintype.card W^p)
    (centre : ↥(occupied l)) :
    SliceChallenge (original f l) zigzag (Fintype.card X^(2*(p+1))) (Fintype.card X) centre := by
  choose dir large under using route_used ok
  have paid (i) : ¬ Unfillable (original f l i) (dir i) (Fintype.card W^p) := by
    obtain ⟨H,cost,same⟩ := off_pick (under i)
    have le := (Nat.mul_le_mul_right n (card_le_univ (routeFiber l i.val))).trans cap
    exact off_read (read_raise cost le) same
  have make (i) : ∃ S ⊆ across d (dir i), S.card = errorWidth (p+1) r ∧
      Aligned S zigzag (dir i) := by
    apply aligned_half zigzag (dir i) _ _ (Subset.refl _)
    · rw [across_card]
      exact room.trans (large i).2
    · rw [zigzag_edges]; exact subset_univ _
  choose B _ sz align using make
  have test := slice_batches (A := B) (r := r) law dir large paid id ((occupied_le l).trans few) align
    (fun i => (align i).1) (fun i => (sz i).ge) centre
  have same (i) : batchTable (original f l) id i = original f l i := by
    funext z
    have one : (univ.filter fun j : ↥(occupied l) => id j = i) = {i} := by
      ext j
      simp only [mem_filter,mem_univ,id_eq,true_and,mem_singleton]
    unfold batchTable subtotal
    rw [one,sum_singleton]
  rw [show batchTable (original f l) id = original f l from funext same] at test
  exact test

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
