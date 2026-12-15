import DeltaCircuitAlgebraicComplexity.ValiantSweepErrorFormula
import DeltaCircuitAlgebraicComplexity.ValiantSweepPortCentre

/-! Fix a single ordinary formula expansion and its exclusive routing
before choosing the three bands, the batching, or the centre. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

variable {K : Type} [Field K] {d t p h r w : ℕ} {a y : Fin w}

def PortTable (K : Type) [Field K] (d p h t r : ℕ) (a y : Fin w) : Prop :=
  let m := mergeWidth (p+h) (r+6)
  ∃ (g : Atom d t → Ports (Fin w) d → K) (u : Atom d t → Atom d t),
    ErrorData p h (r+6) r a y g u ∧
    ∀ C : PortCode (Fin (w/3)) (Fin w),
      PortLaw C (original g u) m (p+h) ∧ PortSingles C (original g u) (p+h) r

theorem port_table (table : ErrorTable K d p h (r+6) t r a y)
    (base : 32+8*2^d ≤ w/3) (room : 4^(p+h) ≤ w/3) (wide : 13+4*4^d ≤ w)
    (pos : 1 ≤ p+h) (hd : mergeWidth (p+h) (r+6) ≤ d) (few : allowance d t ≤ w^p) :
    PortTable K d p h t r a y := by
  obtain ⟨g,u,data⟩ := table
  refine ⟨g,u,data,fun C => ?_⟩
  have eq := data.2.1
  have ok := data.2.2.1
  have cnt := (atom_count d t).trans few
  have more := cnt.trans (Nat.pow_le_pow_right (by omega : 0 < w) (Nat.le_add_right p h))
  have cap := Nat.mul_le_mul_right (w^h) cnt
  rw [← pow_add] at cap
  have law : PortLaw C (original g u) (mergeWidth (p+h) (r+6)) (p+h) := by
    apply coded_centre C eq ok hd (by omega)
    all_goals simp only [Fintype.card_fin]; omega
  refine ⟨law,coded_singles law ok (port_room pos r) ?_ ?_⟩
  · simpa only [Fintype.card_fin] using more
  · simpa only [Fintype.card_fin] using cap

theorem collapse_ports (small : Chain.family K ∈ VF K) :
    ∃ k : ℕ, ∀ r h d W : ℕ, let p := 8*k+1; let L := r+6; let m := mergeWidth (p+h) L
      m ≤ d → 2^m < 2*(d+1) →
        ∃ w t : ℕ, W < w/3 ∧ 32+8*2^d ≤ w/3 ∧ 4^(p+h) ≤ w/3 ∧
          13+4*4^d ≤ w ∧ 2^L ≤ w ∧ allowance d t < w^p ∧
          Nonempty (PortCode (Fin (w/3)) (Fin w)) ∧
          ∀ a y : Fin w, PortTable K d p h t r a y := by
  obtain ⟨k,all⟩ := collapse_errors small
  refine ⟨k,fun r h d W hd long => ?_⟩
  let P := 8*k+1+h
  obtain ⟨w,t,big,_,room,few,table⟩ :=
    all r h d (3*(W+1+(32+8*2^d)+4^P)+(13+4*4^d)) hd long
  have reserve : W+1+(32+8*2^d)+4^P ≤ w/3 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
    omega
  have lower := (Nat.le_add_right (W+1+(32+8*2^d)) (4^P)).trans reserve
  have base := (Nat.le_add_left (32+8*2^d) (W+1)).trans lower
  have budget := (Nat.le_add_left (4^P) (W+1+(32+8*2^d))).trans reserve
  have great : W < w/3 := (Nat.le_add_right (W+1) (32+8*2^d)).trans lower
  have wide : 13+4*4^d ≤ w := by omega
  exact ⟨w,t,great,base,budget,wide,room,few,port_code_exists (by omega),
    fun a y => port_table (table a y) base budget wide (by omega) hd few.le⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
