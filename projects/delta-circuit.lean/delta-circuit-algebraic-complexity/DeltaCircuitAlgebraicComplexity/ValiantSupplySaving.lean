import DeltaCircuitAlgebraicComplexity.ValiantRouteBudget
import Mathlib.Tactic.FieldSimp

/-! Uniform saving for all trees at a fixed chain length. The sites
may differ between trees; the terminals and the step size do not. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement
open Mixed

def stepSize (d : ℕ) : ℝ := 1 / ((d:ℝ)+1)^2

private theorem budget_arithmetic (d w C n h : ℝ) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hn : 128*C+8 ≤ n) (hh : h ≤ C*w) :
    let m := d+1
    let u := 1/m^2
    w * (2*d - u * (n*m/4) + d*u^2*m^2) + 2*u*(16*h*m) + w/m ≤ 2*d*w := by
  let m := d+1
  let u := 1/m^2
  have hm : 0 < m := by unfold m; linarith
  have hu : 0 < u := by unfold u; positivity
  have first := mul_le_mul_of_nonneg_left hn (show 0 ≤ w*u*m/4 by positivity)
  have second := mul_le_mul_of_nonneg_left hh (show 0 ≤ 32*u*m by positivity)
  have fixed : w * (2*d - u * ((128*C+8)*m/4) + d*u^2*m^2) +
      2*u*(16*(C*w)*m) + w/m ≤ 2*d*w := by
    unfold u
    field_simp
    unfold m
    nlinarith
  change w * (2*d - u * (n*m/4) + d*u^2*m^2) + 2*u*(16*h*m) + w/m ≤ 2*d*w
  linarith only [first, second, fixed]

theorem saving {s : Profile ℕ} {d n C w : ℕ}
    (ord : s.slots.Perm (List.range (d+1))) (fits : 4^n ≤ d+1)
    (scales : 128*C+8 ≤ n) (depth : s.longest ≤ C*w) :
    supply d w (stepSize d) (site s n) s + (w:ℝ)/(d+1) ≤ 2*d*w := by
  have step : 0 ≤ stepSize d := by unfold stepSize; positivity
  refine (add_le_add_left (supply_le ord fits w step) _).trans ?_
  exact budget_arithmetic d w C n s.longest (by positivity) (by positivity)
    (by exact_mod_cast scales) (by exact_mod_cast depth)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Placement
