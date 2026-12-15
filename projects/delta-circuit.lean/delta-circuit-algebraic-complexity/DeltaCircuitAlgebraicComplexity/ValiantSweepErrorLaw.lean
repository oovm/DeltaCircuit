import DeltaCircuitAlgebraicComplexity.ValiantSweepRoutedErrors

/-! The alternating test is independent of the formula. Each native
direction supplies its own aligned window. In the singleton partition
the approximation lower bound concerns the original subtotals themselves. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {J W K : Type} [Field K] [Fintype W] [Fintype J]
  {d m p L n v r : ℕ} {f : J → Ports W d → K} {l : J → J} {a y : W}

def zigzag (i : ℕ) : Bool := decide (i % 2 = 0)

theorem zigzag_edges (d : ℕ) : across d zigzag = univ := by
  ext i
  simp only [across,mem_filter,mem_univ,true_and,iff_true,zigzag,ne_eq,decide_eq_decide]
  omega

def errorWidth (p r : ℕ) := 4*(3*p+1)+2+r

theorem error_room (p r : ℕ) : 2*errorWidth p r ≤ mergeWidth p (r+6) := by
  unfold errorWidth mergeWidth groupExponent
  rw [show r+6-1 = r+5 by omega]
  nlinarith [Nat.zero_le (p*r)]

def BatchResistance (g : J → Ports W d → K) (m p : ℕ) : Prop :=
  let w := Fintype.card W
  ∀ (dir : J → Side), (∀ j, Route d m (dir j)) →
    (∀ j, ¬ Unfillable (g j) (dir j) (w^p)) →
    ∀ (I : Type) [Fintype I] [DecidableEq I] (tag : J → I), Fintype.card I ≤ w^p →
    ∀ (c : Side) (A : I → Finset (Fin d)) (v r : ℕ), (∀ j, Aligned (A (tag j)) c (dir j)) →
    (∀ i, A i ⊆ across d c) → (∀ i, (A i).card = v) → errorWidth p r ≤ v →
    ∃ i j, i ≠ j ∧ RobustBatch A c (w^(2*p)) (3*p+1) v r (batchTable g tag i) ∧
      RobustBatch A c (w^(2*p)) (3*p+1) v r (batchTable g tag j)

theorem batch_resistance
    (eq : ∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, f i z)
    (ok : Routed f (mergeWidth p L) n l) (hd : mergeWidth p L ≤ d)
    (pos : 1 ≤ L) (wide : 32+8*2^d ≤ Fintype.card W)
    (few : Fintype.card J ≤ Fintype.card W^p) (cap : Fintype.card J*n ≤ Fintype.card W^p) :
    BatchResistance (original f l) (mergeWidth p L) p :=
  fun dir large paid _ _ _ tag count c A _ _ =>
    routed_errors eq ok hd pos wide few cap dir large paid tag count c A

def SingleResistance (g : J → Ports W d → K) (m p r : ℕ) : Prop :=
  let w := Fintype.card W
  let v := errorWidth p r
  ∃ (dir : J → Side) (A : J → Finset (Fin d)),
    (∀ j, Route d m (dir j) ∧ ¬ Unfillable (g j) (dir j) (w^p) ∧
      Aligned (A j) zigzag (dir j) ∧ (A j).card = v) ∧
    ∃ i j, i ≠ j ∧ RobustBatch A zigzag (w^(2*p)) (3*p+1) v r (g i) ∧
      RobustBatch A zigzag (w^(2*p)) (3*p+1) v r (g j)

theorem single_resistance (law : BatchResistance (original f l) m p)
    (ok : Routed f m n l) (room : 2*errorWidth p r ≤ m)
    (few : Fintype.card J ≤ Fintype.card W^p) (cap : Fintype.card J*n ≤ Fintype.card W^p) :
    SingleResistance (original f l) m p r := by
  choose dir large under using route_used ok
  have paid (i) : ¬ Unfillable (original f l i) (dir i) (Fintype.card W^p) := by
    obtain ⟨H,cost,same⟩ := off_pick (under i)
    have le := (Nat.mul_le_mul_right n (card_le_univ (routeFiber l i.val))).trans cap
    exact off_read (read_raise cost le) same
  have make (i) : ∃ S ⊆ across d (dir i), S.card = errorWidth p r ∧ Aligned S zigzag (dir i) := by
    apply aligned_half zigzag (dir i) _ _ (Subset.refl _)
    · rw [across_card]
      exact room.trans (large i).2
    · rw [zigzag_edges]; exact subset_univ _
  choose A _ sz align using make
  have test := law dir large paid _ id ((occupied_le l).trans few) zigzag A (errorWidth p r) r
    align (fun i => (align i).1) sz le_rfl
  have same (i) : batchTable (original f l) id i = original f l i := by
    funext z
    have one : (univ.filter fun j : ↥(occupied l) => id j = i) = {i} := by
      ext j
      simp only [mem_filter,mem_univ,id_eq,true_and,mem_singleton]
    unfold batchTable subtotal
    rw [one,sum_singleton]
  simp only [same] at test
  exact ⟨dir,A,fun j => ⟨large j,paid j,align j,sz j⟩,test⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
