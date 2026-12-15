import DeltaCircuitAlgebraicComplexity.ValiantWeightFilter
import DeltaCircuitAlgebraicComplexity.ValiantHardLayer

/-! Clear monomials missing any designated group without assumptions on degrees or cancellations. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
open MvPolynomial Finset
open scoped Classical

variable {σ I A K : Type} [Field K]
abbrev Input (σ I A : Type) := σ ⊕ (I × A)

variable [DecidableEq I]

def weight (i : I) : Input σ I A → ℕ
  | .inl _ => 0
  | .inr (j,_) => if j = i then 1 else 0

def dropGroup (i : I) (p : MvPolynomial (Input σ I A) K) :=
  bind₁ (WeightFilter.scale (weight i) 0) p

theorem simple_drop (i : I) :
    Simple (WeightFilter.scale (weight (σ := σ) (A := A) i) (0 : K)) := by
  rintro (x | ⟨j,a⟩)
  · exact .inr ⟨.inl x,by simp [WeightFilter.scale,weight]⟩
  · by_cases e : j = i
    · exact .inl ⟨0,by simp [WeightFilter.scale,weight,e]⟩
    · exact .inr ⟨.inr (j,a),by simp [WeightFilter.scale,weight,e]⟩

/-- Apply one finite difference per selected group. -/
def keep : List I → MvPolynomial (Input σ I A) K → MvPolynomial (Input σ I A) K
  | [], p => p
  | i::l, p => keep l p - dropGroup i (keep l p)

theorem keep_sub (l : List I) (p q : MvPolynomial (Input σ I A) K) :
    keep l (p-q) = keep l p - keep l q := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [keep,ih,dropGroup,map_sub]
    abel

theorem keep_fixed (l : List I) (p : MvPolynomial (Input σ I A) K)
    (ok : ∀ i ∈ l, dropGroup i p = 0) : keep l p = p := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [keep,ih (fun j hj => ok j (by simp [hj])),ok i (by simp),sub_zero]

theorem keep_support (l : List I) (p : MvPolynomial (Input σ I A) K) {d}
    (hd : d ∈ (keep l p).support) :
    d ∈ p.support ∧ ∀ i ∈ l, ∃ a : A, d (.inr (i,a)) ≠ 0 := by
  induction l with
  | nil => exact ⟨hd,by simp⟩
  | cons i l ih =>
    rw [mem_support_iff,keep,coeff_sub,dropGroup,WeightFilter.scale_coeff] at hd
    have prev : d ∈ (keep l p).support := by
      rw [mem_support_iff]
      intro h
      simp [h] at hd
    obtain ⟨hp,rest⟩ := ih prev
    refine ⟨hp,fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl|mem
    · by_contra! missing
      have no : Finsupp.weight (weight j) d = 0 := by
        rw [Finsupp.weight_apply,Finsupp.sum]
        apply sum_eq_zero
        rintro (x|⟨i,a⟩) _
        · simp [weight]
        · by_cases h : i = j <;> simp [weight,h,missing]
      simp [no] at hd
    · exact rest _ mem

end DeltaCircuit.AlgebraicComplexity.Valiant.Amplify
