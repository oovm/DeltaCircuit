import DeltaCircuitAlgebraicComplexity.ValiantSweepPatternCover

/-! Ordinary formulas would have to supply all the exact patterns on
one and the same expansion, at arbitrarily large alphabet size. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {W K : Type} [Field K] [Fintype W] {d p h L t : ℕ} {a y : W}

def PatternTable (K : Type) [Field K] (d p h L t : ℕ) (a y : W) : Prop :=
  let w := Fintype.card W
  let m := mergeWidth (p+h) L
  ∃ (g : Atom d t → Ports W d → K) (u : Atom d t → Atom d t), Pure g ∧
    (∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, g i z) ∧
    Routed g m (w^h) u ∧ Exclusive g m (w^h) u ∧
    (∀ i, ∃ z, Off z ∧ original g u i z ≠ 0) ∧
    (∀ c, Route d m c → RotationLaw (original g u) c (p+h) L) ∧
    SharedRoutes g u (p+h) L (w^h) ∧ ContactLaw (original g u) m (w^(p+h)) L ∧
    CatalogueLaw (original g u) m (p+h)

theorem contact_patterns (table : ContactTable K d p h L t a y)
    (wide : 32 + 8*2^d ≤ Fintype.card W) (few : allowance d t ≤ Fintype.card W^p)
    (pos : 1 ≤ L) (hd : mergeWidth (p+h) L ≤ d) :
    PatternTable K d p h L t a y := by
  obtain ⟨g,u,pure,eq,ok,ex,nonzero,rotation,shared,contact⟩ := table
  have cnt := (atom_count d t).trans few
  have more := cnt.trans (Nat.pow_le_pow_right (by omega : 0 < Fintype.card W) (Nat.le_add_right p h))
  have cap := Nat.mul_le_mul_right (Fintype.card W^h) cnt
  rw [← pow_add] at cap
  exact ⟨g,u,pure,eq,ok,ex,nonzero,rotation,shared,contact,
    pattern_catalogues (window_patterns eq ok hd pos wide more cap)⟩

theorem collapse_patterns (small : Chain.family K ∈ VF K) :
    ∃ k : ℕ, ∀ L h d W : ℕ, let p := 8*k+1; let m := mergeWidth (p+h) L
      1 ≤ L → m ≤ d → 2^m < 2*(d+1) →
        ∃ w t : ℕ, W < w ∧ 32+8*2^d ≤ w ∧ 2^L ≤ w ∧ allowance d t < w^p ∧
          ∀ a y : Fin w, PatternTable K d p h L t a y := by
  obtain ⟨k,all⟩ := collapse_contact small
  refine ⟨k,fun L h d W pos hd long => ?_⟩
  obtain ⟨w,t,wide,room,few,table⟩ := all L h d (W+32+8*2^d) pos hd long
  refine ⟨w,t,by omega,by omega,room,few,fun a y => ?_⟩
  apply contact_patterns (table a y) _ _ pos hd
  · rw [Fintype.card_fin]; omega
  · rw [Fintype.card_fin]; exact few.le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
