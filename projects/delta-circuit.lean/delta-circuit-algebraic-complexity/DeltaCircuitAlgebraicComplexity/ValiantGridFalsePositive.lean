import DeltaCircuitAlgebraicComplexity.ValiantGridLocalFormula
import DeltaCircuitAlgebraicComplexity.ValiantCoefficientRepair

/-! At the target degree the local checker retains exactly one monomial.
One-hot evaluation has erased exponentially many independent constraints. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
open LocalWitness MvPolynomial Finset
open scoped Classical

variable {n : ℕ}

def weights (K : Type) [Field K] (z : Record n) :=
  ∏ v : Vertex n, ∏ p : Port, bind₁ (Sum.elim X (bit K))
    (literal K (Variables n) (wire n v p) (z v p))

theorem local_expand (K : Type) [Field K] (n : ℕ) :
    localCheck K n = ∑ z : Record n, monomial (addr z) 1 * weights K z := by
  rw [localCheck,verifier,map_prod]
  simp only [factor,map_sum,map_mul,bind₁_X_right,Sum.elim_inl,map_prod]
  let f := fun (v : Vertex n) (u : Port → Bool) => X (v,u) * ∏ p : Port,
    bind₁ (Sum.elim X (bit K)) (literal K (Variables n) (wire n v p) (u p))
  calc
    _ = ∏ v, ∑ u, f v u := by
      apply prod_congr rfl
      intro v _
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext u
      simp only [Finset.mem_univ]
    _ = ∑ z : Record n, ∏ v, f v (z v) := Fintype.prod_sum (κ := fun _ => Port → Bool) f
    _ = _ := by
      apply sum_congr rfl
      intro z _
      unfold f
      rw [prod_mul_distrib,addr,monomial_sum_one]
      rfl

theorem literal_zero (K : Type) [Field K] (w : Option (Edge n)) (b : Bool) :
    constantCoeff (bind₁ (Sum.elim X (bit K)) (literal K (Variables n) w b)) =
      if b then 0 else 1 := by
  cases w <;> cases b <;> simp [literal,bit]

def blank (n : ℕ) : Record n := fun _ _ => false

theorem weight_zero (K : Type) [Field K] (z : Record n) :
    constantCoeff (weights K z) = if z = blank n then 1 else 0 := by
  simp only [weights,map_prod,literal_zero]
  split
  · rename_i h
    simp [h,blank]
  · rename_i h
    obtain ⟨v,hv⟩ := Function.ne_iff.mp h
    obtain ⟨p,hp⟩ := Function.ne_iff.mp hv
    apply prod_eq_zero (mem_univ v)
    apply prod_eq_zero (mem_univ p)
    simp [blank] at hp
    simp [hp]

theorem target_coeff (K : Type) [Field K] (d : Variables n →₀ ℕ)
    (hd : d.degree = (n+1)^2) :
    (localCheck K n).coeff d = if addr (blank n) = d then 1 else 0 := by
  rw [local_expand,coeff_sum]
  have step (z : Record n) :
      (monomial (addr z) (1 : K) * weights K z).coeff d =
        if z = blank n then (if addr (blank n) = d then 1 else 0) else 0 := by
    rw [coeff_monomial_mul']
    by_cases le : addr z ≤ d
    · have eq : addr z = d := le.eq_or_lt.resolve_right fun lt => by
        have := Finsupp.degree_strictMono lt
        rw [degree,hd] at this
        exact lt_irrefl _ this
      rw [ite_eq_left le,← eq,tsub_self,← constantCoeff_eq,weight_zero,one_mul]
      split <;> simp_all
    · rw [ite_eq_right le]
      split
      · rename_i he
        subst z
        exact (ite_eq_right (fun h => le (le_of_eq h))).symm
      · rfl
  simp_rw [step]
  simp

theorem local_layer (K : Type) [Field K] (n : ℕ) :
    homogeneousComponent ((n+1)^2) (localCheck K n) = monomial (addr (blank n)) 1 := by
  ext1 d
  rw [coeff_homogeneousComponent,coeff_monomial]
  by_cases hd : d.degree = (n+1)^2
  · rw [ite_eq_left hd,target_coeff K d hd]
  · have ne : addr (blank n) ≠ d := fun eq => hd (eq ▸ degree (blank n))
    simp [hd,ne]

theorem blank_coeff (K : Type) [Field K] (n : ℕ) :
    (partition K (wire n)).coeff (addr (blank n)) = 1 := by
  rw [record_read]
  apply ite_eq_left
  refine ⟨fun _ => false,?_⟩
  funext v p
  simp only [view,Function.comp_apply,blank]
  cases wire n v p <;> rfl

theorem missed (K : Type) [Field K] (n : ℕ) :
    Repair.errors (partition K (wire n)) (localCheck K n) ((n+1)^2) =
      (partition K (wire n)).support.erase (addr (blank n)) := by
  have hom : (partition K (wire n)).IsHomogeneous ((n+1)^2) := grid_homogeneous K n
  rw [Repair.errors,map_sub,local_layer,homogeneousComponent_of_mem hom,ite_eq_left rfl]
  ext d
  by_cases h : addr (blank n) = d
  · subst d
    simp [mem_support_iff,blank_coeff]
  · simp [mem_support_iff,coeff_monomial,h,Ne.symm h]

theorem missed_count (K : Type) [Field K] (n : ℕ) :
    (Repair.errors (partition K (wire n)) (localCheck K n) ((n+1)^2)).card =
      2^(2*n*(n+1)) - 1 := by
  have mem : addr (blank n) ∈ (partition K (wire n)).support := by
    simp [mem_support_iff,blank_coeff]
  rw [missed,card_erase_of_mem mem,support_size]

end DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
