import DeltaCircuitAlgebraicComplexity.ValiantPathPositives
import DeltaCircuitAlgebraicComplexity.ValiantCoefficientRepair

/-!
A finite test suite can be fitted after it is announced. Only the
disagreements with the starting formula contribute to the size bound.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant
open MvPolynomial Finset

variable {K σ : Type} [Field K] {q : MvPolynomial σ K} {s i : ℕ}

namespace Repair

/-- Overwrite the requested coefficients and leave every other address unchanged. -/
theorem overwrite (hq : Formula q s) (p : MvPolynomial σ K) (B : Finset (σ →₀ ℕ))
    (deg : ∀ d ∈ B, d.degree ≤ i) :
    ∃ r, Formula r (s + B.card*(i+1) + 1) ∧
      (∀ d ∈ B, r.coeff d = p.coeff d) ∧ (∀ d ∉ B, r.coeff d = q.coeff d) := by
  classical
  let f := fun d => monomial d (p.coeff d - q.coeff d)
  obtain ⟨_, t, ht⟩ := Formula.sum (s := i) B f
    (fun d hd => ⟨_, Tree.monomial d _, deg d hd⟩)
  obtain ⟨_, a, ha⟩ := hq
  refine ⟨_, ⟨_, a.add t, Nat.add_le_add_right (Nat.add_le_add ha ht) _⟩, ?_, ?_⟩
  · intro d hd
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [coeff_sum, Finset.sum_eq_single_of_mem d hd]
    · simp [f]
    · intro e _ ne
      simp [f, ne]
  · intro d hd
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [coeff_sum, Finset.sum_eq_zero, add_zero]
    intro e he
    have ne : e ≠ d := fun eq => hd (eq ▸ he)
    simp [f, ne]

/-- Even all zero coefficients together cannot force a large formula
if only a sparse set of nonzero coefficients is checked. -/
theorem sparse_positives (p : MvPolynomial σ K) (B : Finset (σ →₀ ℕ))
    (deg : ∀ d ∈ B, d.degree ≤ i) :
    ∃ r, Formula r (B.card*(i+1)) ∧
      ∀ d, d ∈ B ∨ p.coeff d = 0 → r.coeff d = p.coeff d := by
  classical
  let f := fun d => monomial d (p.coeff d)
  refine ⟨_, Formula.sum (s := i) B f
    (fun d hd => ⟨_, Tree.monomial d _, deg d hd⟩), ?_⟩
  intro d h
  rw [coeff_sum]
  by_cases hd : d ∈ B
  · rw [Finset.sum_eq_single_of_mem d hd]
    · simp [f]
    · intro e _ ne
      simp [f, ne]
  · rw [h.resolve_left hd]
    apply Finset.sum_eq_zero
    intro e he
    have ne : e ≠ d := fun eq => hd (eq ▸ he)
    simp [f, ne]

end Repair

namespace Chain

/-- One formula fits all connected paths and every announced test of bounded degree. -/
theorem fit_tests (K : Type) [Field K] (n : ℕ) (B : Finset (Vars n →₀ ℕ))
    (deg : ∀ d ∈ B, d.degree ≤ n+2) :
    ∃ r : MvPolynomial (Vars n) K,
      Formula r (n*((n+1)*(n+1)) + ((n+1)+(n+1)) + B.card*(n+3)) ∧
      (∀ d ∈ B, r.coeff d = (squareEntry K n).coeff d) ∧
      ∀ e, wires e (slots n) 0 0 →
        r.coeff (Mixed.powers ((slots n).map (pick e))) = 1 := by
  classical
  obtain ⟨q,s,tr,count,positive⟩ := positive_optimum K n
  obtain ⟨r, cost, hit, keep⟩ :=
    Repair.overwrite (show Formula q s from ⟨_,tr,le_rfl⟩) (squareEntry K n) B deg
  rw [show s + B.card*(n+2+1) + 1 =
    n*((n+1)*(n+1)) + ((n+1)+(n+1)) + B.card*(n+3) by rw [← count]; ring] at cost
  refine ⟨r,cost,hit,?_⟩
  intro e good
  by_cases hd : Mixed.powers ((slots n).map (pick e)) ∈ B
  · rw [hit _ hd, squareEntry, coefficient K _ (slots_nodup n) _ _ e, ite_eq_left good]
  · rw [keep _ hd, positive e good]

end Chain
end DeltaCircuit.AlgebraicComplexity.Valiant
