import DeltaCircuitAlgebraicComplexity.ValiantSpecializeTargets
import DeltaCircuitAlgebraicComplexity.ValiantChainComplete

/-! Simultaneous finite prefixes suffice to test polynomial budgets in all three weak models. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
open MvPolynomial Finset
open scoped Classical

variable {V : ℕ → Type} {K : Type} [Field K]

def Prefix (p : ∀ n, MvPolynomial (V n) ℤ) (M : Model) (b : ℕ → ℕ)
    (N : ℕ) (K : Type) [Field K] : Prop :=
  ∀ i : Fin N, feasible M (over K (p i.val)) (b i.val)

theorem finite_prefix {p : ∀ n, MvPolynomial (V n) ℤ} {M : Model} {b : ℕ → ℕ} {N : ℕ}
    (h : Prefix p M b N K) (B : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : Finite L), Prefix p M b N L ∧
      (ringChar K ≠ 0 → ringChar L = ringChar K) ∧ (ringChar K = 0 → B < ringChar L) := by
  obtain ⟨L,field,fin,u,hu,hp,hz⟩ := simultaneous_char (J := Fin N)
    (V := fun i => V i.val) (fun i => p i.val) (fun _ => M) (fun i => b i.val)
    (fun i => over K (p i.val)) h B
  refine ⟨L,field,fin,fun i => ?_,hp,hz⟩
  obtain ⟨ok,err⟩ := hu i
  have eq : u i = over L (p i.val) := by
    apply sub_eq_zero.mp
    apply MvPolynomial.support_eq_empty.mp
    rw [err,sub_self,support_zero]
  exact eq ▸ ok

def Excludes (p : ∀ n, MvPolynomial (V n) ℤ) (M : Model) : Prop :=
  ∀ a d : ℕ, ∃ N, ∀ (L : Type) [Field L] [Finite L],
    ¬ Prefix p M (fun n => a * (n+1)^d) N L

theorem Excludes.reject {p : ∀ n, MvPolynomial (V n) ℤ} {M : Model}
    (h : Excludes p M) (a d : ℕ)
    (small : ∀ n, feasible M (over K (p n)) (a * (n+1)^d)) : False := by
  obtain ⟨N,bad⟩ := h a d
  have all : Prefix p M (fun n => a * (n+1)^d) N K := fun i => small i.val
  obtain ⟨L,field,fin,ok,_⟩ := finite_prefix all 0
  exact bad L ok

theorem path_separation (K : Type) [Field K] (h : Excludes pathTask .formula) :
    VF K ⊂ VBP K := by
  apply (Chain.separation_iff K).mpr
  rintro ⟨_,a,d,small⟩
  exact h.reject (K := K) a d (fun n => by rw [path_over]; exact small n)

theorem tree_separation (K : Type) [Field K] (h : Excludes treeTask (.program .branch)) :
    VBP K ⊂ VP K := by
  apply Fork.separation_of_balanced
  rintro ⟨_,a,d,small⟩
  exact h.reject (K := K) a d (fun n => by rw [tree_over]; exact small n)

theorem grid_separation (K : Type) [Field K] (h : Excludes grid (.program .circuit)) :
    VP K ⊂ VNP K := by
  apply SquareGrid.separation
  rintro ⟨_,a,d,small⟩
  exact h.reject (K := K) a d (fun n => by rw [grid_over]; exact small n)

end DeltaCircuit.AlgebraicComplexity.Valiant.Specialize
