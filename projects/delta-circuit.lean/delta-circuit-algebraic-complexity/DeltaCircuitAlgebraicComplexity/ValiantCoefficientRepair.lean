import DeltaCircuitAlgebraicComplexity.ValiantChainLayer
import DeltaCircuitAlgebraicComplexity.ValiantHardLayer

/-!
Repair an arbitrary finite exception set of formal coefficients with a
sum of monomials. The exceptional addresses can depend on the candidate.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant
open MvPolynomial Finset

variable {K σ : Type} [Field K] {m : Mode} {p q : MvPolynomial σ K} {s k i : ℕ}

theorem Tree.monomial (d : σ →₀ ℕ) (c : K) : Tree (MvPolynomial.monomial d c) d.degree := by
  induction d using Finsupp.induction₂ with
  | zero => exact .leaf (.inl ⟨c, rfl⟩)
  | add_single x n d _ _ ih =>
    rw [monomial_add_single, map_add, Finsupp.degree_single]
    clear * - ih n
    induction n with
    | zero => simpa using ih
    | succ n step =>
      rw [pow_succ, ← mul_assoc, ← Nat.add_assoc]
      exact step.mul (.leaf (.inr ⟨x,rfl⟩))

namespace Repair

/-- Record every discrepancy in a specified degree, without enumerating the field. -/
def errors (p q : MvPolynomial σ K) (i : ℕ) :=
  (homogeneousComponent i (p-q)).support

theorem mem_errors (d : σ →₀ ℕ) :
    d ∈ errors p q i ↔ d.degree = i ∧ q.coeff d ≠ p.coeff d := by
  rw [errors, support_homogeneousComponent, mem_filter, mem_support_iff, coeff_sub]
  exact and_comm.trans (and_congr_right fun _ => sub_ne_zero.trans ne_comm)

theorem correction (h : (errors p q i).card ≤ k) :
    Formula (homogeneousComponent i (p-q)) (k*(i+1)) := by
  have rep := homogeneousComponent_apply i (p-q)
  let A := errors p q i
  have build := Formula.sum (s := i) A (fun d => monomial d ((p-q).coeff d))
    (fun d hd => ⟨_, Tree.monomial d _, (mem_errors d |>.mp hd).1.le⟩)
  have e : homogeneousComponent i (p-q) = ∑ d ∈ A, monomial d ((p-q).coeff d) := by
    simpa only [A, errors, support_homogeneousComponent] using rep
  obtain ⟨j, tree, cost⟩ := build
  rw [e]
  exact ⟨j, tree, cost.trans (Nat.mul_le_mul_right _ h)⟩

theorem corrected {d : σ →₀ ℕ} (hd : d.degree = i) :
    (q + homogeneousComponent i (p-q)).coeff d = p.coeff d := by
  simp [coeff_homogeneousComponent, hd]

theorem program (hq : Computes m q s) (h : (errors p q i).card ≤ k) :
    LowDegree.Answers m p i (s + (2*(k*(i+1))+1) + 1) := by
  have branch := (correction h).toBranch
  have build : Computes m (homogeneousComponent i (p-q)) (2*(k*(i+1))+1) := by
    cases m
    · exact branch
    · exact branch_to_circuit branch
  exact ⟨_, hq.add build, fun _ hd => corrected hd⟩

theorem formula (hq : Formula q s) (h : (errors p q i).card ≤ k) :
    ∃ r, Formula r (s+k*(i+1)+1) ∧ ∀ d : σ →₀ ℕ, d.degree = i → r.coeff d = p.coeff d := by
  obtain ⟨_, a, ha⟩ := hq
  obtain ⟨_, b, hb⟩ := correction h
  exact ⟨_, ⟨_, a.add b, Nat.add_le_add_right (Nat.add_le_add ha hb) _⟩, fun _ hd => corrected hd⟩

end Repair
end DeltaCircuit.AlgebraicComplexity.Valiant
