import DeltaCircuitAlgebraicComplexity.ValiantSweepPackedScale

/-! A cheap cover must have a cut with many overloaded edges.
The saturation threshold need not be the tree budget. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live EdgeProbe
open scoped Classical

variable {J R W K : Type} [Field K] [Fintype W] [Fintype J] [Fintype R]
  {d p L h n : ℕ} {f : J → Ports W d → K} {l : J → J} {a y : W}

def lightEdges (d h : ℕ) (cuts : R → Cut) :=
  (range d).filter fun i => (active d cuts i).card ≤ h

def crowded (d h : ℕ) (cuts : R → Cut) (c : Cut) :=
  (boundary c d).filter fun i => h < (active d cuts i).card

theorem split_load (d h : ℕ) (cuts : R → Cut) (c : Cut) :
    (retained d (lightEdges d h cuts) c).card + (crowded d h cuts c).card =
      (boundary c d).card := by
  have eq : retained d (lightEdges d h cuts) c =
      (boundary c d).filter fun i => (active d cuts i).card ≤ h := by
    ext i
    simp only [retained,lightEdges,mem_inter,mem_filter,boundary]
    tauto
  rw [eq]
  simpa only [crowded,not_le] using card_filter_add_card_filter_not
    (s := boundary c d) (fun i => (active d cuts i).card ≤ h)

def testWidth (p h : ℕ) := 2*h*(p+p)+2

theorem light_gap {w G q : ℕ} (two : 2 ≤ q) (fit : w < q^(2*h)) (few : G ≤ w^p) :
    2 * (G * w^p) < q ^ testWidth p h := by
  calc
    _ ≤ q * (w^p * w^p) := Nat.mul_le_mul two (Nat.mul_le_mul_right _ few)
    _ = q * w^(p+p) := by rw [pow_add]
    _ ≤ q * (q^(2*h))^(p+p) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fit.le _)
    _ = q ^ (1+2*h*(p+p)) := by rw [pow_add q 1,pow_one,pow_mul q (2*h)]
    _ < _ := Nat.pow_lt_pow_right two (by unfold testWidth; omega)

theorem crowded_cover
    (eq : ∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, f i z)
    (ok : Routed f (mergeWidth p L) n l) (hd : mergeWidth p L ≤ d)
    (pos : 1 ≤ L) (wide : 13 ≤ Fintype.card W) (capH : 1 ≤ h) (room : 2^h ≤ Fintype.card W)
    (few : Fintype.card J ≤ Fintype.card W ^ p) (cap : Fintype.card J*n ≤ Fintype.card W ^ p)
    (cuts : R → Cut) (large : ∀ k, Route d (mergeWidth p L) (cuts k))
    (cover : ∀ i, ∃ k, ¬ Unfillable (original f l i) (cuts k) (Fintype.card W ^ p)) :
    ∃ k, (boundary (cuts k) d).card <
      (crowded d h cuts (cuts k)).card + testWidth p h := by
  by_contra! sparse
  obtain ⟨q,two,fits,top⟩ := packed_alphabet capH room
  have small (i) (hi : i ∈ lightEdges d h cuts) : q ^ (active d cuts i).card ≤ Fintype.card W :=
    (Nat.pow_le_pow_right (by omega : 0 < q) (mem_filter.mp hi).2).trans fits
  have left (k) : testWidth p h ≤ (retained d (lightEdges d h cuts) (cuts k)).card := by
    have := split_load d h cuts (cuts k)
    have := sparse k
    omega
  obtain ⟨j,hard⟩ := simultaneous_retained (lightEdges d h cuts) eq ok hd cap cuts large
    (by omega : 0 < q) small left (light_gap two top few) (packed_loss pos wide few cap)
  obtain ⟨k,cheap⟩ := cover j
  exact cheap (hard k)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
