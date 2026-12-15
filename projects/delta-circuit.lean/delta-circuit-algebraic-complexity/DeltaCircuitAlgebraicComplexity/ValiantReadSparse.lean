import DeltaCircuitAlgebraicComplexity.ValiantReadRectangle

/-! Low-frequency variables cannot occupy many distinct rows and many
distinct columns in two layers with a middle layer between them.
Their positions may depend on the entire formula. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
open MvPolynomial Finset ProbeSpace
open scoped Classical

open Quartic
variable {K : Type} [Field K] {s n t : ℕ} {R : Vars n → ℕ} {l r : State n}

def lowRows (R : Vars n → ℕ) (t : ℕ) (l : State n) :=
  univ.filter fun i : State n => ∃ j, R (some l,i,j) ≤ t

def lowCols (R : Vars n → ℕ) (t : ℕ) (l : State n) :=
  univ.filter fun j : State n => ∃ i, R (some l,i,j) ≤ t

theorem Ledger.sparse (tree : Ledger (squareEntry K n) s R)
    (hl : 0 < l.val) (gap : l.val+1 < r.val) (u v : ℕ)
    (many : 1 < (lowRows R u l).card * (lowCols R v r).card) :
    (lowRows R u l).card * (lowCols R v r).card ≤
      2 * ((lowRows R u l).card * u + (lowCols R v r).card * v) := by
  let A := lowRows R u l
  let B := lowCols R v r
  have findL (i : State n) : ∃ j, i ∈ A → R (some l,i,j) ≤ u := by
    by_cases ha : i ∈ A
    · obtain ⟨j,h⟩ := (mem_filter.mp ha).2
      exact ⟨j,fun _ => h⟩
    exact ⟨0,fun h => (ha h).elim⟩
  have findH (j : State n) : ∃ i, j ∈ B → R (some r,i,j) ≤ v := by
    by_cases hb : j ∈ B
    · obtain ⟨i,h⟩ := (mem_filter.mp hb).2
      exact ⟨i,fun _ => h⟩
    exact ⟨0,fun h => (hb h).elim⟩
  choose L cheapL using findL
  choose H cheapH using findH
  let f : ↥A ↪ State n := ⟨Subtype.val,Subtype.val_injective⟩
  let g : ↥B ↪ State n := ⟨Subtype.val,Subtype.val_injective⟩
  have nt : Nontrivial (↥A × ↥B) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe]
    exact many)
  have test := tree.rectangle hl (Nat.lt_succ_self l.val) gap f g L H
  have left : (∑ i, R (leftPick l f L i)) ≤ ∑ _ : ↥A, u :=
    sum_le_sum fun i _ => cheapL i.val i.property
  have right : (∑ j, R (rightPick r g H j)) ≤ ∑ _ : ↥B, v :=
    sum_le_sum fun j _ => cheapH j.val j.property
  simpa only [sum_const,card_univ,Fintype.card_coe,smul_eq_mul] using
    test.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add left right))

theorem Ledger.dichotomy (tree : Ledger (squareEntry K n) s R)
    (hl : 0 < l.val) (gap : l.val+1 < r.val) (pos : 0 < t) :
    (lowRows R t l).card ≤ 4*t ∨ (lowCols R t r).card ≤ 4*t := by
  by_contra! h
  let a := (lowRows R t l).card
  let b := (lowCols R t r).card
  have x : 4*t < a := h.1
  have y : 4*t < b := h.2
  have high : 1 < a*b := by nlinarith
  have bound : a*b ≤ 2*(a*t+b*t) := tree.sparse hl gap t t high
  nlinarith [Nat.mul_lt_mul_of_pos_right x (show 0 < b by omega),
    Nat.mul_lt_mul_of_pos_right y (show 0 < a by omega)]

def light (R : Vars n → ℕ) (t : ℕ) (l : State n) : Finset (PairAt n) :=
  univ.filter fun z => R (some l,z) ≤ t

theorem row_count (R : Vars n → ℕ) (t : ℕ) (l : State n) :
    (light R t l).card ≤ (lowRows R t l).card * (n+1) := by
  have sub : light R t l ⊆ lowRows R t l ×ˢ (univ : Finset (State n)) := by
    intro z hz
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,z.2,(mem_filter.mp hz).2⟩,mem_univ _⟩
  simpa [State] using card_le_card sub

theorem col_count (R : Vars n → ℕ) (t : ℕ) (l : State n) :
    (light R t l).card ≤ (lowCols R t l).card * (n+1) := by
  have sub : light R t l ⊆ (univ : Finset (State n)) ×ˢ lowCols R t l := by
    intro z hz
    exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,z.1,(mem_filter.mp hz).2⟩⟩
  simpa [State,mul_comm] using card_le_card sub

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
