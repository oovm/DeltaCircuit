import DeltaCircuitAlgebraicComplexity.ValiantAmplifyWitness

/-! Compare the same polynomial allowance for coefficient errors on both sides at sixth-power cost. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
open MvPolynomial Finset
open scoped Classical

variable {K : Type} [Field K]

def approximateBranch (K : Type) [Field K] : Set (Family K) :=
  {p | Admissible p ∧ ∃ a b d : ℕ, ∀ n, ∃ q : MvPolynomial (p.vars n) K,
    Computes .branch q (a*(n+1)^6) ∧ (q - p.poly n).support.card ≤ b*(n+1)^d}

theorem simulate : approximate K ⊆ approximateBranch K := by
  rintro p ⟨adm,a,b,d,h⟩
  refine ⟨adm,2*a+1,b,d,fun n => ?_⟩
  obtain ⟨q,small,close⟩ := h n
  refine ⟨q,small.toBranch.weaken ?_,close⟩
  rw [add_mul,one_mul,mul_assoc]
  exact Nat.add_le_add_left (Nat.one_le_pow _ _ (Nat.succ_pos n)) _

theorem exact_branch :
    AtScale (K := K) (Computes .branch) (fun n => (n+1)^6) ⊆ approximateBranch K := by
  rintro p ⟨adm,a,h⟩
  exact ⟨adm,a,0,0,fun n => ⟨_,h n,by simp⟩⟩

theorem strict (K : Type) [Field K] : approximate K ⊂ approximateBranch K :=
  ⟨simulate,fun back => (branch_witness K).2 (back (exact_branch (branch_witness K).1))⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
