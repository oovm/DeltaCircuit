import DeltaCircuitAlgebraicComplexity.ValiantSweepPackedCompletion
import Mathlib.Data.Nat.Log

/-! Use the very same width as for an L-leaf test. A slot alphabet of
size w carries L symbols from a dyadic alphabet with q^(2L) > w. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live EdgeProbe
open scoped Classical

variable {p L w G n : ℕ}

theorem packed_alphabet (pos : 1 ≤ L) (room : 2^L ≤ w) :
    ∃ q : ℕ, 2 ≤ q ∧ q^L ≤ w ∧ w < q^(2*L) := by
  have two : 2 ≤ 2^L := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) pos
  let k := Nat.log (2^L) w
  have big : 1 ≤ k := Nat.log_pos two room
  refine ⟨2^k,by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) big,?_,?_⟩
  · rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_log_le_self _ (by omega)
  have top : w < (2^L)^(k+1) := Nat.lt_pow_succ_log_self two w
  apply top.trans_le
  rw [← pow_mul,← pow_mul,show k*(2*L) = L*(k+k) by ring]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

theorem packed_gap {q : ℕ} (two : 2 ≤ q) (fit : w < q^(2*L)) (few : G ≤ w^p) :
    2 * (G * w^p) < q ^ mergeWidth p L := by
  have pos : 0 < q := by omega
  have spare : 1+2*L*(p+p) < mergeWidth p L := by
    unfold mergeWidth groupExponent
    rw [show 2*L*(p+p) = (p+p)*L*2 by ring]
    omega
  calc
    _ ≤ q * (w^p * w^p) := Nat.mul_le_mul two (Nat.mul_le_mul_right _ few)
    _ = q * w^(p+p) := by rw [pow_add]
    _ ≤ q * (q^(2*L))^(p+p) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fit.le _)
    _ = q ^ (1+2*L*(p+p)) := by rw [pow_add q 1,pow_one,pow_mul q (2*L)]
    _ < _ := Nat.pow_lt_pow_right two spare

theorem packed_loss (pos : 1 ≤ L) (wide : 13 ≤ w) (few : G ≤ w^p) (cap : G*n ≤ w^p) :
    2 * (G * 2 * twoCost (G*n) (w^p)) < w ^ mergeWidth p L := by
  have big : p ≤ groupExponent p p L := by
    have le := Nat.mul_le_mul_left (p+p) pos
    rw [mul_one] at le
    unfold groupExponent
    omega
  have step := common_gap wide few p
  calc
    _ = G * twoCost (G*n) (w^p) * 4 := by ring
    _ ≤ G * (w^p + twoCost (w^p) (w^p)) * w :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ ((twoCost_mono cap le_rfl).trans
        (Nat.le_add_left _ _))) (by omega)
    _ < w^(p*5+p*2+1) * w := Nat.mul_lt_mul_of_pos_right step (by omega)
    _ ≤ _ := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by omega) (by unfold mergeWidth; omega)

variable {J R W K : Type} [Field K] [Fintype W] [Fintype J] [Fintype R]
  {d : ℕ} {f : J → Ports W d → K} {l : J → J} {a y : W}

theorem congested_routes
    (eq : ∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, f i z)
    (ok : Routed f (mergeWidth p L) n l) (hd : mergeWidth p L ≤ d)
    (pos : 1 ≤ L) (wide : 13 ≤ Fintype.card W) (room : 2^L ≤ Fintype.card W)
    (few : Fintype.card J ≤ Fintype.card W ^ p) (cap : Fintype.card J*n ≤ Fintype.card W ^ p)
    (cuts : R → Cut) (large : ∀ k, Route d (mergeWidth p L) (cuts k))
    (sparse : ∀ i, (active d cuts i).card ≤ L) :
    ∃ j, ∀ k, Unfillable (original f l j) (cuts k) (Fintype.card W ^ p) := by
  obtain ⟨q,two,fits,top⟩ := packed_alphabet pos room
  exact simultaneous_unfillable eq ok hd cap cuts large (by omega : 0 < q)
    (fun i => (Nat.pow_le_pow_right (by omega : 0 < q) (sparse i)).trans fits)
    (packed_gap two top few) (packed_loss pos wide few cap)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
