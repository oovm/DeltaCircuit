import DeltaCircuitAlgebraicComplexity.ValiantReadAdjacent

/-! For sufficiently wide chains, precisely the adjacent pairs of internal
layers admit a single formula reading every one of their entries at
most t times. No size restriction is needed in either direction. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
open MvPolynomial Finset ProbeSpace
open scoped Classical

open Quartic
variable {K : Type} [Field K] {s n t : ℕ} {R : Vars n → ℕ} {l r : State n}

def TwoLayers (K : Type) [Field K] (l r : State n) (t : ℕ) : Prop :=
  ∃ s R, Ledger (squareEntry K n) s R ∧
    ∀ i j, R (some l,i,j) ≤ t ∧ R (some r,i,j) ≤ t

theorem two_layers_iff (K : Type) [Field K] (hl : 0 < l.val) (order : l.val < r.val)
    (pos : 0 < t) (wide : 4*t < n+1) : TwoLayers K l r t ↔ l.val+1 = r.val := by
  constructor
  · rintro ⟨s,R,tree,cheap⟩
    by_contra ne
    have left : lowRows R t l = univ := by
      ext i
      exact iff_of_true (mem_filter.mpr ⟨mem_univ _,0,(cheap i 0).1⟩) (mem_univ _)
    have right : lowCols R t r = univ := by
      ext j
      exact iff_of_true (mem_filter.mpr ⟨mem_univ _,0,(cheap 0 j).2⟩) (mem_univ _)
    have pair := tree.dichotomy hl (show l.val+1 < r.val by omega) pos
    simp only [left,right,card_univ,State,Fintype.card_fin] at pair
    omega
  · intro next
    obtain ⟨s,R,h,counts⟩ := adjacent_chain K l r next
    exact ⟨s,R,h,fun i j => ⟨(counts i j).1.le.trans pos,(counts i j).2.le.trans pos⟩⟩

def lowFraction {σ : Type} [Fintype σ] (R : σ → ℕ) (t m : ℕ) :=
  Fintype.card σ ≤ m * (rare R t).card

theorem Ledger.fraction {m : ℕ} (h : Ledger (squareEntry K n) s R)
    (pos : 0 < t) (share : lowFraction R t m) : n+2 ≤ m*(4*t+4) := by
  have bound := share.trans (Nat.mul_le_mul_left _ (h.rare_bound pos))
  simp only [Vars,Var,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,← pow_two] at bound
  rw [← mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_right bound (by positivity)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
