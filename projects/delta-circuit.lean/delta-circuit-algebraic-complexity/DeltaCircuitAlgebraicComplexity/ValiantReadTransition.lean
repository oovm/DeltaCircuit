import DeltaCircuitAlgebraicComplexity.ValiantReadSparse

/-! Locate one transition on the actual chain. Before it the cheap variables
fit in a few rows; after it they fit in a few columns. Only two adjacent
internal layers are exempt. Count even the unused boundary variables. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
open MvPolynomial Finset ProbeSpace
open scoped Classical

open Quartic
variable {K : Type} [Field K] {s n t : ℕ} {R : Vars n → ℕ} {l r : State n}

theorem Ledger.transition (tree : Ledger (squareEntry K n) s R) (pos : 0 < t) :
    ∃ p : ℕ, 0 < p ∧ p ≤ n+1 ∧
      (∀ i : State n, 0 < i.val → i.val < p → (lowRows R t i).card ≤ 4*t) ∧
      (∀ i : State n, p+1 < i.val → (lowCols R t i).card ≤ 4*t) := by
  let S := univ.filter fun i : State n => 0 < i.val ∧ 4*t < (lowRows R t i).card
  by_cases h : S.Nonempty
  · let j := S.min' h
    have bad := (mem_filter.mp (min'_mem S h)).2
    refine ⟨j.val,bad.1,j.isLt.le,?_,?_⟩
    · intro i hi before
      by_contra! many
      exact (not_le.mpr before) (show j ≤ i from min'_le _ _ (mem_filter.mpr ⟨mem_univ _,hi,many⟩))
    · intro i later
      exact (tree.dichotomy bad.1 later pos).resolve_left (not_le.mpr bad.2)
  · refine ⟨n+1,by omega,le_rfl,?_,fun i later => by omega⟩
    intro i hi _
    by_contra! many
    exact h ⟨i,mem_filter.mpr ⟨mem_univ _,hi,many⟩⟩

def rare {σ : Type} [Fintype σ] (R : σ → ℕ) (t : ℕ) := univ.filter fun x => R x ≤ t

def rareAt (R : Vars n → ℕ) (t : ℕ) (i : Option (State n)) :=
  univ.filter fun z : PairAt n => R (i,z) ≤ t

theorem rare_count (R : Vars n → ℕ) (t : ℕ) :
    (rare R t).card = ∑ i : Option (State n), (rareAt R t i).card := by
  simp only [rare,rareAt,card_filter]
  exact Fintype.sum_prod_type _

theorem Ledger.rare_bound (tree : Ledger (squareEntry K n) s R) (pos : 0 < t) :
    (rare R t).card ≤ (4*t+4)*(n+1)^2 := by
  obtain ⟨p,_,_,before,after⟩ := tree.transition pos
  let E := univ.filter fun i : State n => i.val = 0 ∨ i.val = p ∨ i.val = p+1
  have few : E.card ≤ 3 := by
    have le : E.card ≤ ({0,p,p+1} : Finset ℕ).card := by
      apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
      intro i h
      change i.val ∈ ({0,p,p+1} : Finset ℕ)
      simpa only [mem_insert,mem_singleton] using (mem_filter.mp h).2
    have small := card_insert_le p ({p+1} : Finset ℕ)
    simp only [card_singleton] at small
    exact le.trans ((card_insert_le _ _).trans (by omega))
  have cap (i : Option (State n)) : (rareAt R t i).card ≤ (n+1)^2 := by
    simpa only [PairAt,State,Fintype.card_prod,Fintype.card_fin,pow_two] using
      card_le_univ (rareAt R t i)
  have per (i : State n) : (rareAt R t (some i)).card ≤
      4*t*(n+1) + (if i ∈ E then (n+1)^2 else 0) := by
    by_cases mem : i ∈ E
    · rw [ite_eq_left mem]; exact (cap _).trans (Nat.le_add_left _ _)
    rw [ite_eq_right mem,add_zero]
    simp only [E,mem_filter,mem_univ,true_and,not_or] at mem
    by_cases h : i.val < p
    · exact (row_count R t i).trans (Nat.mul_le_mul_right _ (before i (by omega) h))
    exact (col_count R t i).trans (Nat.mul_le_mul_right _ (after i (by omega)))
  have bound := sum_le_sum (s := univ) (fun i _ => per i)
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter] at bound
  simp only [sum_const,card_univ,State,Fintype.card_fin,smul_eq_mul] at bound
  rw [rare_count,Fintype.sum_option]
  have x := cap none
  have y := Nat.mul_le_mul_right ((n+1)^2) few
  nlinarith only [x,y,bound]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
