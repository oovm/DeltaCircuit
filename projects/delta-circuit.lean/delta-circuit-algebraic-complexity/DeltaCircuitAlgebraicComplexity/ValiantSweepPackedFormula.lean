import DeltaCircuitAlgebraicComplexity.ValiantSweepPackedMisses
import DeltaCircuitAlgebraicComplexity.ValiantSweepSharedEdges
import DeltaCircuitAlgebraicComplexity.ValiantSweepSignatureFormula

/-! Quantifiers for ordinary formulas. Choose the expansion and grouping
once, then test every finite list of routes and every reserve s. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live EdgeProbe
open scoped Classical

variable {W K : Type} [Field K] [Fintype W] {d p h L t : ℕ} {a b : W}

def PackedTable (K : Type) [Field K] (d p h L t : ℕ) (a b : W) : Prop :=
  let w := Fintype.card W
  let m := mergeWidth (p+h) L
  ∃ (g : Atom d t → Ports W d → K) (u : Atom d t → Atom d t), Pure g ∧
    (∀ z, target K (List.range (d+1)) a b (input a b z) = ∑ i, g i z) ∧
    Routed g m (w^h) u ∧ Exclusive g m (w^h) u ∧
    (∀ i, ∃ z, Off z ∧ original g u i z ≠ 0) ∧
    (∀ c, Route d m c → RotationLaw (original g u) c (p+h) L) ∧
    L < (occupied u).card ∧
    SharedRoutes g u (p+h) L (w^h) ∧
    (∀ (R : Type) [Fintype R] (cuts : R → Cut) (H : ℕ), 1 ≤ H → 2^H ≤ w →
      (∀ k, Route d m (cuts k)) →
      (∀ i, ∃ k, ¬ Unfillable (original g u i) (cuts k) (w^(p+h))) →
      ∃ k, (boundary (cuts k) d).card <
        (crowded d H cuts (cuts k)).card + testWidth (p+h) H) ∧
    ∀ (R : Type) [Fintype R] (cuts : R → Cut) (s : ℕ), (∀ k, Route d m (cuts k)) →
      (∀ i, (active d cuts i).card + s ≤ L) →
      s < (missed (original g u) cuts (w^(p+h))).card

theorem rotation_packed (table : RotationTable K d p h L t a b)
    (wide : 13 ≤ Fintype.card W) (room : 2^L ≤ Fintype.card W)
    (few : allowance d t ≤ Fintype.card W ^ p) (pos : 1 ≤ L) (hd : mergeWidth (p+h) L ≤ d) :
    PackedTable K d p h L t a b := by
  obtain ⟨g,u,pure,eq,ok,ex,nonzero,rotation⟩ := table
  have cnt := (atom_count d t).trans few
  have more := cnt.trans (Nat.pow_le_pow_right (by omega : 0 < Fintype.card W) (Nat.le_add_right p h))
  have cap := Nat.mul_le_mul_right (Fintype.card W^h) cnt
  rw [← pow_add] at cap
  refine ⟨g,u,pure,eq,ok,ex,nonzero,rotation,?_,shared_routes eq ok ex hd pos wide room more cap,
    fun R _ cuts H hp fit => crowded_cover eq ok hd pos wide hp fit more cap cuts,
    fun R _ cuts s large slack => many_missed eq ok hd pos wide room more cap cuts large slack⟩
  have empty := many_missed eq ok hd pos wide room more cap (fun k : Empty => k.elim)
    (fun k => k.elim) (h := L) (fun i => by simp [active])
  simpa [missed] using empty

theorem collapse_packed (small : Chain.family K ∈ VF K) :
    ∃ k : ℕ, ∀ L h d W : ℕ, let p := 8*k+1; let m := mergeWidth (p+h) L
      1 ≤ L → m ≤ d → 2^m < 2*(d+1) →
        ∃ w t : ℕ, W+12 < w ∧ 2^L ≤ w ∧ allowance d t < w^p ∧
          ∀ a b : Fin w, PackedTable K d p h L t a b := by
  obtain ⟨k,all⟩ := collapse_rotation small
  refine ⟨k,fun L h d W pos hd long => ?_⟩
  obtain ⟨w,t,wide,few,table⟩ := all L h d (W+2^L) pos hd long
  have base : W+12 < w := lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_add_right W (2^L)) 12) wide
  have room : 2^L ≤ w := (Nat.le_add_left (2^L) W).trans ((Nat.le_add_right _ 12).trans wide.le)
  refine ⟨w,t,base,room,few,fun a b => ?_⟩
  apply rotation_packed (table a b) _ _ _ pos hd
  · rw [Fintype.card_fin]; exact Nat.succ_le_of_lt ((Nat.le_add_left 12 W).trans_lt base)
  · rw [Fintype.card_fin]; exact room
  · rw [Fintype.card_fin]; exact few.le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
