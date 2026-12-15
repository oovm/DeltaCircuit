import DeltaCircuitAlgebraicComplexity.ValiantSweepPortFormula
import DeltaCircuitAlgebraicComplexity.ValiantSweepSliceRotation

/-! The same expansion supports the three-band experiments and all
paired projections. Its number of occupied groups is controlled by
the degree alone, independently of the formula size and width. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {K : Type} [Field K] {d t p h r w : ℕ} {a y : Fin w}

def SliceTable (K : Type) [Field K] (d p h t r : ℕ) (a y : Fin w) : Prop :=
  let m := mergeWidth (p+h) (r+6)
  let s := w/3
  let b := s^(2*(p+h+1))
  ∃ (g : Atom d t → Ports (Fin w) d → K) (u : Atom d t → Atom d t),
    ErrorData p h (r+6) r a y g u ∧
    (∀ C : PortCode (Fin s) (Fin w),
      PortLaw C (original g u) m (p+h) ∧ PortSingles C (original g u) (p+h) r) ∧
    AllSelections (Fin s) (original g u) m (p+h) ∧
    Fintype.card ↥(occupied u) ≤ 2^d ∧
    ∀ centre : ↥(occupied u), SliceChallenge (original g u) zigzag b s centre ∧
      SliceLocked (original g u) zigzag b ((w-s)/2^d) centre

theorem slice_table (table : PortTable K d p h t r a y)
    (base : 32+8*2^d ≤ w/3) (room : 4^(p+h) ≤ w/3) (wide : 13+4*4^d ≤ w)
    (pos : 1 ≤ p+h) (hd : mergeWidth (p+h) (r+6) ≤ d) (few : allowance d t ≤ w^p) :
    SliceTable K d p h t r a y := by
  obtain ⟨g,u,data,codes⟩ := table
  have eq := data.2.1
  have ok := data.2.2.1
  have count := exclusive_count ok data.2.2.2.1
  have cnt := (atom_count d t).trans few
  have more := cnt.trans (Nat.pow_le_pow_right (by omega : 0 < w) (Nat.le_add_right p h))
  have cap := Nat.mul_le_mul_right (w^h) cnt
  rw [← pow_add] at cap
  have law : AllSelections (Fin (w/3)) (original g u) (mergeWidth (p+h) (r+6)) (p+h) := by
    intro P e apart clear
    apply selected_centre apart clear eq ok hd (by omega)
    all_goals simp only [Fintype.card_fin]; omega
  refine ⟨g,u,data,codes,law,count,fun centre => ?_⟩
  have test := slice_singles law ok (port_room pos r) (by simpa using more) (by simpa using cap) centre
  simp only [Fintype.card_fin] at test
  refine ⟨test,choose_slice_opponent test ?_⟩
  rw [Fintype.card_fin]
  have le : (Fintype.card ↥(occupied u) - 1) * ((w-w/3)/2^d) ≤ w-w/3 :=
    (Nat.mul_le_mul_right _ (le_trans (Nat.sub_le _ _) count)).trans (Nat.mul_div_le _ _)
  omega

theorem collapse_slices (small : Chain.family K ∈ VF K) :
    ∃ k : ℕ, ∀ r h d W : ℕ, let p := 8*k+1; let L := r+6; let m := mergeWidth (p+h) L
      m ≤ d → 2^m < 2*(d+1) →
        ∃ w t : ℕ, W < w/3 ∧ 32+8*2^d ≤ w/3 ∧ 4^(p+h) ≤ w/3 ∧
          13+4*4^d ≤ w ∧ 2^L ≤ w ∧ allowance d t < w^p ∧
          Nonempty (PortCode (Fin (w/3)) (Fin w)) ∧
          ∀ a y : Fin w, SliceTable K d p h t r a y := by
  obtain ⟨k,all⟩ := collapse_ports small
  refine ⟨k,fun r h d W hd long => ?_⟩
  obtain ⟨w,t,big,base,room,wide,pow,few,nonempty,table⟩ := all r h d W hd long
  exact ⟨w,t,big,base,room,wide,pow,few,nonempty,
    fun a y => slice_table (table a y) base room wide (by omega) hd few.le⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
