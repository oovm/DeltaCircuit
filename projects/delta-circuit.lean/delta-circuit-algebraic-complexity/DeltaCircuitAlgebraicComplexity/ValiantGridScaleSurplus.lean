import DeltaCircuitAlgebraicComplexity.ValiantGridBlockAccounting

/-! Keep the surplus proportional to the number of scales. Only the
terminal block is discounted; the decoder still pays its full cost. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal Placement Placement.Directions
variable {d n w C B : ℕ} {K : Type} [Field K] {c : ℝ} {F : Gauge (Arena d) K}

def allowance (d n : ℕ) : ℝ := n / (8 * ((d:ℝ)+1))

theorem scale_surplus {s : Profile ℕ} (ord : s.slots.Perm (List.range (d+1)))
    (size : 4^n ≤ d+1) (scales : 256*C+16 ≤ n) (depth : s.longest ≤ C*w) :
    supply d w (stepSize d) (site s n) s + w * allowance d n + (w:ℝ)/(d+1) ≤ 2*d*w := by
  have m : 0 < (d:ℝ)+1 := by positivity
  have a : 256*(C:ℝ)+16 ≤ n := by exact_mod_cast scales
  have b : (s.longest:ℝ) ≤ C*(w:ℝ) := by exact_mod_cast depth
  have h : 32*(s.longest:ℝ)+2*w ≤ n*(w:ℝ)/8 := by
    linarith only [b,mul_le_mul_of_nonneg_right a (Nat.cast_nonneg w)]
  apply le_trans (add_le_add_left (add_le_add_left
    (supply_le ord size w (u := stepSize d) (by unfold stepSize; positivity)) _) _)
  unfold stepSize allowance
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h m.le,Nat.cast_nonneg (α := ℝ) w]

theorem AdmissiblePrice.exclude_block (a : AdmissiblePrice c F) (hc : 0 < c)
    (low : blockRate d c (allowance d n) ≤ F.val (fullBlock d K))
    (add : Addition (F.cost c hc.le) B)
    (size : 4^n ≤ d+1) (scales : 256*C+16 ≤ n) (hw : 0 < w) :
    ¬ Representable K (List.range (d+1)) (0 : Fin (2^w)) 0 (C*w)
      (2^(w / ((B+1)*(d+1)))) := by
  rintro ⟨gs,count,ok,eq⟩
  have total := expose_sum (d := d) 0 0 gs eq
  have nz : (gs.map (expose d 0 0)).sum ≠ 0 := total ▸ equality_ne_zero d K 0
  obtain ⟨g,hg,_,le⟩ := (add w).witness (Nat.cast_nonneg B) (expose d 0 0) _ gs count nz
  rw [total,block_terminal_price F hc] at le
  have log : 2*d - allowance d n ≤ c * Real.log (F.val (fullBlock d K)) := by
    have pos : 0 < F.val (fullBlock d K) := (log_block F (List.finRange d)).1
    rw [mul_comm c,← div_le_iff₀ hc,Real.le_log_iff_exp_le pos]
    have eq := blockRate_pow d 1 c (allowance d n)
    rw [pow_one,Nat.cast_one,mul_one] at eq
    exact eq.ge.trans low
  have tree := a.tree_bound hc size g (ok g hg).order
  have save := scale_surplus (ok g hg).order size scales (ok g hg).depth
  linarith only [mul_le_mul_of_nonneg_left log (Nat.cast_nonneg w),le,tree,save,
    premium_lt d B w hw]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
