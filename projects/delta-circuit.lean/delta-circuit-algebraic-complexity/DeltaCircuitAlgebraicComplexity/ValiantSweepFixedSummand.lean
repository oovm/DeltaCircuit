import DeltaCircuitAlgebraicComplexity.ValiantSweepCutExpansion

/-! Select a single original subtotal with a loss independent of the alphabet. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Matrix
open scoped Classical

open Finset Live

variable {K Q J : Type} [Field K] {d m p w t : ℕ}

/-- The target includes every off-diagonal zero of the independent
equalities, over the same coefficient field as the candidate. -/
def equalityTable (K : Type) [Field K] (d w : ℕ) (z : Ports (Fin w) d) : K :=
  if z.1 = z.2 then 1 else 0

theorem fixed_summand {B : ℝ} (P : (Ports (Fin w) d → K) → ℝ)
    (add : Terminal.BinaryBound P B) (pos : 0 ≤ B) (hw : 0 < w)
    (F : Directions d m → Ports (Fin w) d → K)
    (eq : ∀ z, equalityTable K d w z = ∑ i, F i z) :
    ∃ i, F i ≠ 0 ∧ P (equalityTable K d w) ≤ P (F i) + B*d := by
  let s := (univ : Finset (Directions d m)).toList
  have e : (s.map F).sum = equalityTable K d w := by
    rw [show s = (univ : Finset (Directions d m)).toList from rfl,Finset.sum_map_toList]
    funext z
    rw [Finset.sum_apply,eq]
  have nz : (s.map F).sum ≠ 0 := by
    rw [e]
    intro h
    have v := congrFun h (line (fun _ => (⟨0,hw⟩ : Fin w)))
    simp [equalityTable,line] at v
  have cnt : s.length ≤ 2^d := by
    simpa only [s,length_toList,card_univ] using direction_count d m
  obtain ⟨i,_,hi,h⟩ := add.witness pos F d s cnt nz
  rw [e] at h
  exact ⟨i,hi,h⟩

/-- A single table must be expensive before the direction is read.
A lower bound on every wide cut of this one table suffices. -/
theorem CutExpansion.expensive {B : ℝ} (h : CutExpansion K d m w p)
    (P : (Ports (Fin w) d → K) → ℝ)
    (add : Terminal.BinaryBound P B) (pos : 0 ≤ B) (hw : 0 < w) :
    ∃ (f : Ports (Fin w) d → K) (c : Side) (r : ℕ), f ≠ 0 ∧
      P (equalityTable K d w) ≤ P f + B*d ∧ m ≤ (boundary c d).card ∧
      r < w^p ∧ Separated (cutTable c f) r := by
  obtain ⟨F,R,eq,cap,low⟩ := h
  obtain ⟨i,nz,near⟩ := fixed_summand P add pos hw F eq
  have small := (single_le_sum (f := R) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_lt cap
  exact ⟨F i,routeSide i.val,R i,nz,near,i.property,small,low i⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
