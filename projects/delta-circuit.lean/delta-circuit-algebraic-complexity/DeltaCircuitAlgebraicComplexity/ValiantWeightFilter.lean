import DeltaCircuitAlgebraicComplexity.ValiantFormulaLayer

/-!
A bounded integer weight test on monomials can be performed inside an
ordinary formula. The exponents are integers even in positive characteristic.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.WeightFilter
open MvPolynomial Finset

variable {σ K : Type} [Field K] {p : MvPolynomial σ K} {s W N : ℕ}

def scale (w : σ → ℕ) (x : K) (j : σ) : MvPolynomial σ K := C (x ^ w j) * X j

theorem scale_monomial (w : σ → ℕ) (x : K) (d : σ →₀ ℕ) (a : K) :
    bind₁ (scale w x) (monomial d a) = C (x ^ Finsupp.weight w d) * monomial d a := by
  induction d using Finsupp.induction₂ with
  | zero => simp [← C_apply]
  | add_single j n d _ _ ih =>
    rw [monomial_add_single, map_mul, ih, map_pow (bind₁ (scale w x)), bind₁_X_right,
      scale, mul_pow, map_add, Finsupp.weight_single, smul_eq_mul, mul_comm n (w j),
      pow_add, pow_mul, map_mul, map_pow C (x ^ w j)]
    ring

theorem scale_coeff (p : MvPolynomial σ K) (w : σ → ℕ) (x : K) (d : σ →₀ ℕ) :
    (bind₁ (scale w x) p).coeff d = x ^ Finsupp.weight w d * p.coeff d := by
  classical
  conv_lhs => rw [as_sum p]
  rw [map_sum, coeff_sum]
  simp_rw [scale_monomial, coeff_C_mul, coeff_monomial]
  by_cases hd : d ∈ p.support
  · simp [hd]
  · simp [hd, notMem_support_iff.mp hd]

theorem bound (w : σ → ℕ) (hw : ∀ j, w j ≤ W) (d : σ →₀ ℕ) :
    Finsupp.weight w d ≤ d.degree * W := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree_apply, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hw j)

/-- Interpolation only needs to be exact on the addresses to be tested. -/
theorem filter (h : Formula p s) (w : σ → ℕ) (v : Fin N ↪ K) (t : Fin N) :
    ∃ q, Formula q (N*(2*s+3)) ∧
      ∀ d : σ →₀ ℕ, Finsupp.weight w d < N →
        q.coeff d = if Finsupp.weight w d = t.val then p.coeff d else 0 := by
  let f := fun j => C ((Matrix.vandermonde v)⁻¹ t j) * bind₁ (scale w (v j)) p
  have cheap (j : Fin N) : Formula (f j) (2*s+2) := by
    obtain ⟨_, tree, le⟩ := h
    have sub (i : σ) : Formula (scale w (v j) i) 1 :=
      ⟨_, Tree.mul (.leaf (.inl ⟨_,rfl⟩)) (.leaf (.inr ⟨_,rfl⟩)), le_rfl⟩
    obtain ⟨_, tr, cost⟩ := tree.substitute _ sub
    exact ⟨_, Tree.mul (.leaf (.inl ⟨_,rfl⟩)) tr, by omega⟩
  refine ⟨∑ j, f j, by simpa using Formula.sum univ f (fun j _ => cheap j), ?_⟩
  intro d hd
  let z : Fin N := ⟨Finsupp.weight w d,hd⟩
  have inv := Matrix.nonsing_inv_mul (Matrix.vandermonde v)
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr v.injective))
  have e := congrArg (fun A : Matrix (Fin N) (Fin N) K => A t z) inv
  simp only [Matrix.mul_apply, Matrix.vandermonde_apply, Matrix.one_apply] at e
  rw [coeff_sum]
  simp_rw [f, coeff_C_mul, scale_coeff, ← mul_assoc]
  rw [← Finset.sum_mul]
  change (∑ j, (Matrix.vandermonde v)⁻¹ t j * v j ^ z.val) * p.coeff d = _
  rw [e, ite_mul, one_mul, zero_mul]
  simp only [Fin.ext_iff, z, eq_comm]

/-- A cheap candidate only has to answer the part of the degree layer
that also satisfies a bounded weight equation obeyed by the target. -/
theorem restore [Infinite K] {q : MvPolynomial σ K} {D b : ℕ}
    (h : Formula q s) (w : σ → ℕ) (hw : ∀ j, w j ≤ W)
    (hb : b ≤ D*W) (valid : ∀ d : σ →₀ ℕ, d.degree = D → p.coeff d ≠ 0 →
      Finsupp.weight w d = b)
    (ok : ∀ d : σ →₀ ℕ, d.degree = D → Finsupp.weight w d = b → q.coeff d = p.coeff d) :
    ∃ r, Formula r ((D*W+1)*(2*s+3)) ∧
      ∀ d : σ →₀ ℕ, d.degree = D → r.coeff d = p.coeff d := by
  let v : Fin (D*W+1) ↪ K := ⟨fun j => Infinite.natEmbedding K j.val,
    fun _ _ eq => Fin.ext ((Infinite.natEmbedding K).injective eq)⟩
  obtain ⟨r, cost, read⟩ := filter h w v ⟨b, Nat.lt_succ_of_le hb⟩
  refine ⟨r,cost,fun d hd => ?_⟩
  have small := bound w hw d
  rw [hd] at small
  rw [read d (Nat.lt_succ_of_le small)]
  by_cases he : Finsupp.weight w d = b
  · exact (ite_eq_left he).trans (ok d hd he)
  · exact (ite_eq_right he).trans (not_ne_iff.mp (mt (valid d hd) he)).symm

end DeltaCircuit.AlgebraicComplexity.Valiant.WeightFilter
