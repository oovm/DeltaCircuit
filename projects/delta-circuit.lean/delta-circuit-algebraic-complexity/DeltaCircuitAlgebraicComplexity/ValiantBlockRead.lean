import DeltaCircuitAlgebraicComplexity.ValiantWeightFilter

/-! Recover a formal polynomial from one-hot readings and single-block
deletions. The degree cap is global. There is no syntactic restriction
on intermediate gates and no assumption on the field size. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.BlockRead
open MvPolynomial Finset

variable {I A K : Type} [Fintype I] [DecidableEq I] [DecidableEq A] [Field K]
variable {p : MvPolynomial (I × A) K}

def erase (i : I) (p : MvPolynomial (I × A) K) :=
  bind₁ (WeightFilter.scale (fun j => if j.1 = i then 1 else 0) 0) p

def unit (z : I → A) (a : I × A) : K := if z a.1 = a.2 then 1 else 0

def index (z : I → A) : I × A →₀ ℕ := ∑ i, Finsupp.single (i,z i) 1

omit [DecidableEq I] [DecidableEq A] in
theorem degree (z : I → A) : (index z).degree = Fintype.card I := by
  simp [index,map_sum,Finsupp.degree_single]

theorem exponent (z : I → A) (i : I) (a : A) :
    index z (i,a) = if z i = a then 1 else 0 := by
  have e : index z (i,a) = ∑ j : I, Finsupp.single (j,z j) (1 : ℕ) (i,a) :=
    map_sum (Finsupp.applyAddHom (i,a)) (fun j => Finsupp.single (j,z j) (1 : ℕ)) univ
  rw [e,sum_eq_single_of_mem i (mem_univ _)]
  · simp [Finsupp.single_apply]
  · intro j _ ne
    simp [ne]

variable {d : I × A →₀ ℕ}

omit [Fintype I] [DecidableEq A] in
theorem uses (h : d ∈ p.support) (i : I) (zero : erase i p = 0) : ∃ a, d (i,a) ≠ 0 := by
  by_contra! none
  have vanish : Finsupp.weight (fun j : I × A => if j.1 = i then 1 else 0) d = 0 := by
    rw [Finsupp.weight_apply,Finsupp.sum]
    apply sum_eq_zero
    rintro ⟨k,a⟩ _
    by_cases e : k = i <;> simp [e,none]
  have eq := congrArg (fun q : MvPolynomial (I × A) K => q.coeff d) zero
  simp [erase,WeightFilter.scale_coeff,vanish] at eq
  exact mem_support_iff.mp h eq

theorem support_record (cap : p.totalDegree ≤ Fintype.card I) (zeros : ∀ i, erase i p = 0)
    (h : d ∈ p.support) : ∃ z : I → A, index z = d := by
  choose z hz using fun i => uses h i (zeros i)
  have le : index z ≤ d := by
    rintro ⟨i,a⟩
    rw [exponent]
    split
    · rename_i e
      rw [← e]
      exact Nat.pos_of_ne_zero (hz i)
    · exact Nat.zero_le _
  refine ⟨z,le.eq_or_lt.resolve_right fun lt => ?_⟩
  have strict := Finsupp.degree_strictMono lt
  rw [degree] at strict
  exact strict.not_ge ((le_totalDegree h).trans cap)

omit [DecidableEq I] in
theorem read_monomial (z w : I → A) (a : K) :
    eval (unit z) (monomial (index w) a) = if z = w then a else 0 := by
  classical
  have e : monomial (index w) a = C a * monomial (index w) (1 : K) := by
    rw [C_mul_monomial,mul_one]
  rw [e,index,monomial_sum_one,map_mul,eval_C,map_prod]
  change a * (∏ i, eval (unit z) (X (i,w i))) = _
  simp only [eval_X,unit]
  split
  · rename_i h
    simp [h]
  · rename_i h
    obtain ⟨i,ne⟩ := Function.ne_iff.mp h
    rw [prod_eq_zero (mem_univ i) (ite_eq_right ne),mul_zero]

theorem read (cap : p.totalDegree ≤ Fintype.card I) (zeros : ∀ i, erase i p = 0)
    (z : I → A) : eval (unit z) p = p.coeff (index z) := by
  conv_lhs => rw [as_sum p,map_sum]
  have eq (d) (hd : d ∈ p.support) :
      eval (unit z) (monomial d (p.coeff d)) = (monomial d (p.coeff d)).coeff (index z) := by
    obtain ⟨w,rfl⟩ := support_record cap zeros hd
    rw [read_monomial,coeff_monomial]
    split
    · rename_i h
      simp [h]
    · rename_i h
      have ne : index w ≠ index z := by
        intro e
        apply h
        funext i
        have same := congrArg (fun d : I × A →₀ ℕ => d (i,w i)) e
        simpa [exponent] using same.symm
      exact (ite_eq_right ne).symm
  rw [sum_congr rfl eq,← coeff_sum,← as_sum]

theorem recover {q : MvPolynomial (I × A) K}
    (pc : p.totalDegree ≤ Fintype.card I) (pz : ∀ i, erase i p = 0)
    (qc : q.totalDegree ≤ Fintype.card I) (qz : ∀ i, erase i q = 0)
    (same : ∀ z, eval (unit z) p = eval (unit z) q) : p = q := by
  ext1 d
  by_cases h : ∃ z : I → A, index z = d
  · obtain ⟨z,rfl⟩ := h
    rw [← read pc pz,← read qc qz,same]
  · have hp : d ∉ p.support := fun hd => h (support_record pc pz hd)
    have hq : d ∉ q.support := fun hd => h (support_record qc qz hd)
    rw [notMem_support_iff.mp hp,notMem_support_iff.mp hq]

end DeltaCircuit.AlgebraicComplexity.Valiant.BlockRead
