import DeltaCircuitAlgebraicComplexity.ValiantGridTolerance

/-! A dimension-dependent tolerance is enough for strict separation.
Choose the addition premium only after fixing the required precision. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal Placement Placement.Directions
variable {d w n B C : ℕ} {K : Type} [Field K] {P : Cost (Arena d) K}

def tolerance (d : ℕ) : ℝ := 1 / (2 * ((d:ℝ)+1)^3)

theorem tolerance_pos (d : ℕ) : 0 < tolerance d := by unfold tolerance; positivity

theorem total_error {a : ℕ} (depth : a ≤ C*w*(d+1)) (large : C+3 ≤ d+1) :
    2 * ((a:ℝ) + 3*d*w) * tolerance d ≤ w / ((d:ℝ)+1) := by
  have le : (a:ℝ) ≤ (C:ℝ)*w*(d+1) := by exact_mod_cast depth
  have big : (C:ℝ)+3 ≤ (d:ℝ)+1 := by exact_mod_cast large
  have bound := mul_le_mul_of_nonneg_right big (show (0:ℝ) ≤ w*(d+1) by positivity)
  unfold tolerance
  field_simp
  nlinarith only [le,bound,Nat.cast_nonneg (α := ℝ) w]

theorem ApproxTests.exclude (t : ApproxTests P (tolerance d)) (add : Addition P B)
    (size : 4^n ≤ d+1) (scales : 128*C+8 ≤ n) (large : C+3 ≤ d+1) (pos : 0 < w) :
    ¬ Representable K (List.range (d+1)) (0 : Fin (2^w)) 0 (C*w)
      (2^(w / ((2*B+1)*(d+1)))) := by
  rintro ⟨gs,count,ok,eq⟩
  have total := expose_sum (d := d) 0 0 gs eq
  have nz : (gs.map (expose d 0 0)).sum ≠ 0 := total ▸ equality_ne_zero d K 0
  obtain ⟨g,hg,_,le⟩ := (add w).witness (Nat.cast_nonneg B) (expose d 0 0) _ gs count nz
  rw [total] at le
  obtain ⟨ord,depth,cost⟩ := ok g hg
  rw [List.length_range] at cost
  have low := t.target w
  have high := t.tree (tolerance_pos d).le size g ord
  rw [common] at low high
  have small := saving ord size scales depth
  have err := total_error cost large
  have fee := premium_lt d (2*B) w pos
  rw [Nat.cast_mul,Nat.cast_ofNat] at fee
  linarith only [low,high,le,small,err,fee]

theorem separation_of_approx_prices
    (h : ∀ M : ℕ, ∃ d B : ℕ, M ≤ d ∧ ∃ P : Cost (Arena d) K,
      ApproxTests P (tolerance d) ∧ Addition P B) : VF K ⊂ VBP K := by
  apply Scale.separation K
  intro k
  let C := 12*k+5
  let n := 128*C+8
  obtain ⟨d,B,hd,P,t,add⟩ := h (max (4^n) (C+3))
  obtain ⟨fits,large⟩ := max_le_iff.mp hd
  refine ⟨d+1,(2*B+1)*(d+1),Nat.succ_pos _,by positivity,?_⟩
  intro u
  exact ⟨u,(0 : Fin (2^Scale.width u)),(0 : Fin (2^Scale.width u)),le_rfl,t.exclude add (fits.trans (Nat.le_succ d)) (C := C) le_rfl
    (large.trans (Nat.le_succ d)) (w := Scale.width u) (by unfold Scale.width; positivity)⟩

theorem separation_of_approx_gauge
    (h : ∀ M : ℕ, ∃ d : ℕ, M ≤ d ∧ ∃ (F : Gauge (Arena d) K) (c : ℝ) (hc : 0 < c),
      ApproxTests (F.cost c hc.le) (tolerance d)) : VF K ⊂ VBP K := by
  apply separation_of_approx_prices
  intro M
  obtain ⟨d,hd,F,c,hc,t⟩ := h M
  obtain ⟨B,hB⟩ := exists_nat_gt (c * Real.log 2)
  exact ⟨d,B,hd,F.cost c hc.le,t,addition_of_global _ fun _ => F.addition hc.le hB.le⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
