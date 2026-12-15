import DeltaCircuitAlgebraicComplexity.ValiantSweepTwoSiteCriterion

/-! Minimize the total separated rank over arbitrary sums of wide-cut tables. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Matrix
open scoped Classical

open Finset Live

variable {K Q J : Type} [Field K] {d m p w t : ℕ}

/-- A sum of actual tables, allowing a different wide cut for each summand. -/
inductive WideSum (m : ℕ) : (Ports (Fin w) d → K) → ℕ → Prop
  | part {c : Side} {f : Ports (Fin w) d → K} {r : ℕ} (wide : m ≤ (boundary c d).card)
      (low : Separated (cutTable c f) r) : WideSum m f r
  | add {f g : Ports (Fin w) d → K} {r s : ℕ} :
      WideSum m f r → WideSum m g s → WideSum m (f + g) (r+s)

variable {f g : Ports (Fin w) d → K} {r s : ℕ}

theorem WideSum.zero_table (low : WideSum m f r) (z : r = 0) : f = 0 := by
  induction low with
  | @part c f r _ h =>
    obtain ⟨A,inst,u,v,cnt,eq⟩ := h
    letI : IsEmpty A := Fintype.card_eq_zero_iff.mp (cnt.trans z)
    funext x
    have same : join c x x = x := by ext i <;> simp [join]
    have e := eq x x
    simp only [cutTable,same,Finset.univ_eq_empty,Finset.sum_empty] at e
    exact e
  | @add f g r s _ _ l h =>
    rw [l (by omega),h (by omega),zero_add]

theorem wide_sum_exists (fit : m ≤ d) (f : Ports (Fin w) d → K) :
    ∃ r, WideSum m f r := by
  let c : Side := fun i => decide (i % 2 = 0)
  have all : boundary c d = range d := by
    apply Finset.filter_true_of_mem
    intro i _
    simp [c,decide_eq_decide]
    omega
  have wide : m ≤ (boundary c d).card := by rw [all,card_range]; exact fit
  refine ⟨Fintype.card (Ports (Fin w) d),WideSum.part wide ?_⟩
  refine ⟨Ports (Fin w) d,inferInstance,fun i x => if x = i then 1 else 0,
    fun i y => cutTable c f i y,rfl,?_⟩
  intro x y
  simp

def wideRank (fit : m ≤ d) (f : Ports (Fin w) d → K) :=
  Nat.find (wide_sum_exists fit f)

theorem wideRank_spec (fit : m ≤ d) (f : Ports (Fin w) d → K) :
    WideSum m f (wideRank fit f) := Nat.find_spec (wide_sum_exists fit f)

theorem WideSum.cap (low : WideSum m f r) (fit : m ≤ d) :
    wideRank fit f ≤ r := Nat.find_min' (wide_sum_exists fit f) low

theorem wideRank_pos (fit : m ≤ d) (nz : f ≠ 0) : 0 < wideRank fit f :=
  Nat.pos_of_ne_zero fun h => nz ((wideRank_spec fit f).zero_table h)

theorem wideRank_add (fit : m ≤ d) (f g : Ports (Fin w) d → K) :
    wideRank fit (f+g) ≤ wideRank fit f + wideRank fit g :=
  ((wideRank_spec fit f).add (wideRank_spec fit g)).cap fit

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
