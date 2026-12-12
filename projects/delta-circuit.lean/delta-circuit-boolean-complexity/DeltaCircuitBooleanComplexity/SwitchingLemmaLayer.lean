import DeltaCircuitBooleanComplexity.SwitchingLemmaRatio
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace DeltaCircuit.BooleanComplexity

variable {n ℓ d w : Nat} {ι : Type} [Fintype ι]

/-- A single restriction must work for the whole layer. The sigma type counts a
restriction once for each failed subformula; independence is not required. -/
theorem exists_good_layer (family : ι → Dnf n)
    (width : ∀ i, ∀ t ∈ family i, t.length ≤ w)
    (nodup : ∀ i, (family i).TermsNodup) (hd : d ≤ ℓ) (hn : ℓ < n)
    (budget : Fintype.card ι * (8 * w * ℓ) ^ d < (n - ℓ) ^ d) :
    ∃ ρ : CanonicalFamily n ℓ, ∀ i, ¬ (family i).IsBad ρ.val d := by
  classical
  by_contra! allBad
  let forget := fun bad : Σ i, BadFamily (family i) ℓ d => bad.2.val
  have onto : Function.Surjective forget := by
    intro ρ
    obtain ⟨i, fail⟩ := allBad ρ
    exact ⟨⟨i, ρ, fail⟩, rfl⟩
  have pos : 0 < Fintype.card (CanonicalFamily n ℓ) := by
    rw [RandomRestriction.card_canonicalFamily]
    exact Nat.mul_pos (Nat.choose_pos (Nat.le_of_lt hn)) (Nat.pow_pos (by decide))
  apply (Nat.not_lt_of_ge (Nat.mul_le_mul_right ((n - ℓ) ^ d)
    (Fintype.card_le_of_surjective forget onto)))
  rw [Fintype.card_sigma, Finset.sum_mul]
  calc
    _ ≤ ∑ _i : ι, Fintype.card (CanonicalFamily n ℓ) * (8 * w * ℓ) ^ d :=
      Finset.sum_le_sum fun i _ => switching_lemma (family i) (width i) (nodup i) hd hn
    _ = Fintype.card (CanonicalFamily n ℓ) * (Fintype.card ι * (8 * w * ℓ) ^ d) := by
      rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Nat.mul_left_comm]
    _ < _ := Nat.mul_lt_mul_of_pos_left budget pos

/-- Both normal forms refer to the same restricted function, not to the widths
of the original (possibly redundant) list of terms. -/
theorem good_restriction_normal_forms (dnf : Dnf n) (ρ : RandomRestriction n)
    (good : ¬ dnf.IsBad ρ d) :
    ∃ (cnf : Cnf n) (sum : Dnf n),
      (∀ x, cnf.evaluate x = dnf.evaluate (ρ.extend x)) ∧
      (∀ x, sum.evaluate x = dnf.evaluate (ρ.extend x)) ∧
      (∀ t ∈ cnf, t.length < d) ∧ (∀ t ∈ sum, t.length < d) := by
  let tree := DecisionTree.fullTree (Dnf.restrict ρ dnf)
  have height : tree.height < d := Nat.lt_of_not_ge good
  refine ⟨tree.toCnf, tree.toDnf, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [DecisionTree.evaluate_toCnf, DecisionTree.fullTree_evaluate, Dnf.restrict_evaluate]
  · intro x
    rw [DecisionTree.evaluate_toDnf, DecisionTree.fullTree_evaluate, Dnf.restrict_evaluate]
  · exact fun _ ht => lt_of_le_of_lt (tree.length_le_height_of_mem_toCnf ht) height
  · exact fun _ ht => lt_of_le_of_lt (tree.length_le_height_of_mem_toDnf ht) height

end DeltaCircuit.BooleanComplexity
