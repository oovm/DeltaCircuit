import DeltaCircuitAlgebraicComplexity.ValiantSweepPatternFormula
import DeltaCircuitAlgebraicComplexity.ValiantSweepErrorLaw
import DeltaCircuitAlgebraicComplexity.ValiantSweepCentre

/-! Start with the original formula assumption. The exponent of the
formula is fixed before the tolerance and the alphabet lower bound. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {W K : Type} [Field K] [Fintype W] {d p h L t r : ℕ} {a y : W}

def ErrorData (p h L r : ℕ) (a y : W) (g : Atom d t → Ports W d → K)
    (u : Atom d t → Atom d t) : Prop :=
  let w := Fintype.card W
  let m := mergeWidth (p+h) L
  Pure g ∧
    (∀ z, target K (List.range (d+1)) a y (input a y z) = ∑ i, g i z) ∧
    Routed g m (w^h) u ∧ Exclusive g m (w^h) u ∧
    (∀ i, ∃ z, Off z ∧ original g u i z ≠ 0) ∧
    (∀ c, Route d m c → RotationLaw (original g u) c (p+h) L) ∧
    SharedRoutes g u (p+h) L (w^h) ∧ ContactLaw (original g u) m (w^(p+h)) L ∧
    CatalogueLaw (original g u) m (p+h) ∧ BatchResistance (original g u) m (p+h) ∧
    SingleResistance (original g u) m (p+h) r ∧ CentreLaw (original g u) m (p+h)

def ErrorTable (K : Type) [Field K] (d p h L t r : ℕ) (a y : W) : Prop :=
  ∃ (g : Atom d t → Ports W d → K) (u : Atom d t → Atom d t), ErrorData p h L r a y g u

theorem pattern_errors (table : PatternTable K d p h L t a y)
    (wide : 32+8*2^d ≤ Fintype.card W) (few : allowance d t ≤ Fintype.card W^p)
    (pos : 1 ≤ L) (hd : mergeWidth (p+h) L ≤ d)
    (room : 2*errorWidth (p+h) r ≤ mergeWidth (p+h) L) :
    ErrorTable K d p h L t r a y := by
  obtain ⟨g,u,pure,eq,ok,ex,nonzero,rotation,shared,contact,cat⟩ := table
  have cnt := (atom_count d t).trans few
  have more := cnt.trans (Nat.pow_le_pow_right (by omega : 0 < Fintype.card W) (Nat.le_add_right p h))
  have cap := Nat.mul_le_mul_right (Fintype.card W^h) cnt
  rw [← pow_add] at cap
  have law := batch_resistance eq ok hd pos wide more cap
  exact ⟨g,u,pure,eq,ok,ex,nonzero,rotation,shared,contact,cat,law,
    single_resistance law ok room more cap,centre_law eq ok hd pos wide more cap⟩

theorem collapse_errors (small : Chain.family K ∈ VF K) :
    ∃ k : ℕ, ∀ r h d W : ℕ, let p := 8*k+1; let L := r+6; let m := mergeWidth (p+h) L
      m ≤ d → 2^m < 2*(d+1) →
        ∃ w t : ℕ, W < w ∧ 32+8*2^d ≤ w ∧ 2^L ≤ w ∧ allowance d t < w^p ∧
          ∀ a y : Fin w, ErrorTable K d p h L t r a y := by
  obtain ⟨k,all⟩ := collapse_patterns small
  refine ⟨k,fun r h d W hd long => ?_⟩
  obtain ⟨w,t,base,wide,room,few,table⟩ := all (r+6) h d W (by omega) hd long
  refine ⟨w,t,base,wide,room,few,fun a y => ?_⟩
  apply pattern_errors (table a y) _ _ (by omega) hd (error_room _ _)
  · rw [Fintype.card_fin]; exact wide
  · rw [Fintype.card_fin]; exact few.le

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
