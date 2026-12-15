import DeltaCircuitAlgebraicComplexity.ValiantReadShiftedProduct

/-! One actual formula agrees with the target on every sparse substitution
and every legal path coefficient. It assigns one to every full-length
edge tuple, including every broken path. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
open MvPolynomial Finset ProbeSpace
open scoped Classical

open Quartic
variable {K : Type} [Field K] {n k : ℕ}

def mimic (K : Type) [Field K] (n k : ℕ) : MvPolynomial (Vars n) K :=
  approx K (slots n) k 0 0 + shifted K (slots n)

def mimicCost (n k : ℕ) := (1+3*(n+1)*(n+2))^k + (1+(n+2)*((n+1)^2*2))

theorem mimic_size (K : Type) [Field K] (n k : ℕ) :
    Formula (mimic K n k) (mimicCost n k) := by
  obtain ⟨x,a,h⟩ := approx_size K (slots n) k (0 : State n) 0
  obtain ⟨y,b,g⟩ := shift_size (Q := State n) K (slots n)
  have len : (slots n).length = n+2 := by simp [slots]
  simp only [len,State,Fintype.card_fin] at h g
  exact ⟨_,a.add b,by unfold mimicCost; omega⟩

theorem mimic_matches {D : Type} [CommRing D] [Algebra K D] (u : Vars n → D)
    (S : Finset (Option (State n))) (few : S.card ≤ k) (short : k < n+2)
    (fixed : ∀ i ∉ S, unitLayer u i) :
    aeval u (mimic K n k) = aeval u (squareEntry K n) := by
  have lt : S.card < (slots n).toFinset.card := by
    rw [List.toFinset_card_of_nodup (slots_nodup n)]
    rw [show (slots n).length = n+2 by simp [slots]]
    exact few.trans_lt short
  obtain ⟨i,hi,out⟩ := exists_mem_notMem_of_card_lt_card lt
  rw [mimic,map_add,shift_vanish u _ i (List.mem_toFinset.mp hi) (fixed i out),add_zero]
  exact approx_correct u _ (slots_nodup n) S k few (fun i _ => fixed i) 0 0

theorem mimic_coeff (K : Type) [Field K] (short : k < n+2)
    (e : Option (State n) → PairAt n) :
    (mimic K n k).coeff (Mixed.powers ((slots n).map (pick e))) = 1 := by
  rw [mimic,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,shift_coeff K _ (slots_nodup _),add_eq_right]
  apply coeff_eq_zero_of_totalDegree_lt
  apply (approx_degree K _ _ _ _).trans_lt
  change k < (Mixed.powers ((slots n).map (pick e))).degree
  rw [Mixed.powers_degree,List.length_map,show (slots n).length = n+2 by simp [slots]]
  exact short

theorem mimic_wrong (K : Type) [Field K] (short : k < n+2) {x y : Index n} (ne : x ≠ y) :
    (mimic K n k).coeff (Address.addr x y) ≠ (squareEntry K n).coeff (Address.addr x y) := by
  rw [Address.read,ite_eq_right ne,Address.addr,mimic_coeff K short]
  exact one_ne_zero

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Reads
