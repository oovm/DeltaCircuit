import DeltaCircuitAlgebraicComplexity.ValiantChainComplete
import Mathlib.LinearAlgebra.Vandermonde

/-!
A formula of size s has degree at most s+1. Scaling all variables at
s+2 distinct points and interpolating recovers any one homogeneous layer
without sharing subtrees. The hypothesis on the field is explicit.
-/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant
open MvPolynomial Finset

variable {σ K : Type} [Field K] {p q : MvPolynomial σ K} {s t : ℕ}

theorem Tree.degree_bound (h : Tree p s) : p.totalDegree ≤ s+1 := by
  induction h with
  | leaf h => rcases h with ⟨c, rfl⟩ | ⟨x, rfl⟩ <;> simp
  | add _ _ a b => exact (totalDegree_add _ _).trans (by omega)
  | sub _ _ a b => exact (totalDegree_sub _ _).trans (by omega)
  | mul _ _ a b => exact (totalDegree_mul _ _).trans (by omega)

theorem Formula.degree_bound (h : Formula p s) : p.totalDegree ≤ s+1 := by
  obtain ⟨_, tree, le⟩ := h
  exact tree.degree_bound.trans (Nat.add_le_add_right le _)

theorem Formula.sum {ι : Type} (A : Finset ι) (f : ι → MvPolynomial σ K)
    (h : ∀ i ∈ A, Formula (f i) s) : Formula (∑ i ∈ A, f i) (A.card * (s+1)) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨_, .leaf (.inl ⟨0, by simp⟩), Nat.zero_le _⟩
  | @insert i A hi ih =>
    obtain ⟨_, ti, ci⟩ := h i (mem_insert_self ..)
    obtain ⟨_, ta, ca⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.succ_mul]
    exact ⟨_, ti.add ta, by omega⟩

namespace FormulaLayer

theorem scale_coeff (p : MvPolynomial σ K) (x : K) (d : σ →₀ ℕ) :
    (bind₁ (x • (X : σ → MvPolynomial σ K)) p).coeff d = x ^ d.degree * p.coeff d := by
  have local_eq (i : ℕ) :
      (bind₁ (x • (X : σ → MvPolynomial σ K)) (homogeneousComponent i p)).coeff d =
      x ^ d.degree * (homogeneousComponent i p).coeff d := by
    change (aeval (x • (X : σ → MvPolynomial σ K)) _).coeff d = _
    rw [(homogeneousComponent_isHomogeneous i p).aeval_smul, aeval_X_left,
      AlgHom.id_apply, coeff_smul, smul_eq_mul, coeff_homogeneousComponent]
    split
    · next h => rw [h]
    · simp
  conv_lhs => rw [← sum_homogeneousComponent p]
  rw [map_sum, coeff_sum]
  simp_rw [local_eq]
  rw [← Finset.mul_sum, ← coeff_sum, sum_homogeneousComponent]

private theorem scaled_formula (h : Formula p s) (a x : K) :
    Formula (C a * bind₁ (x • (X : σ → MvPolynomial σ K)) p) (2*s+2) := by
  obtain ⟨_, tree, le⟩ := h
  have cheap (j : σ) : Formula ((x • (X : σ → MvPolynomial σ K)) j) 1 := by
    rw [Pi.smul_apply, smul_eq_C_mul]
    exact ⟨_, Tree.mul (.leaf (.inl ⟨x, rfl⟩)) (.leaf (.inr ⟨j, rfl⟩)), le_rfl⟩
  obtain ⟨_, tr, b⟩ := tree.substitute _ cheap
  exact ⟨_, Tree.mul (.leaf (.inl ⟨a, rfl⟩)) tr, by omega⟩

theorem interpolate {N : ℕ} (v : Fin N ↪ K) (hp : p.totalDegree < N) (i : Fin N) :
    homogeneousComponent i.val p = ∑ j, C ((Matrix.vandermonde v)⁻¹ i j) *
      bind₁ (v j • (X : σ → MvPolynomial σ K)) p := by
  classical
  ext1 d
  rw [coeff_homogeneousComponent, coeff_sum]
  simp_rw [coeff_C_mul, scale_coeff, ← mul_assoc]
  rw [← Finset.sum_mul]
  by_cases hd : d.degree < N
  · let z : Fin N := ⟨d.degree, hd⟩
    have inv := Matrix.nonsing_inv_mul (Matrix.vandermonde v)
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr v.injective))
    have e := congrArg (fun A : Matrix (Fin N) (Fin N) K => A i z) inv
    simp only [Matrix.mul_apply, Matrix.vandermonde_apply, Matrix.one_apply] at e
    change _ = (∑ j, (Matrix.vandermonde v)⁻¹ i j * v j ^ z.val) * p.coeff d
    rw [e, ite_mul, one_mul, zero_mul]
    simp only [Fin.ext_iff, z, eq_comm]
  · have zero : p.coeff d = 0 := coeff_eq_zero_of_totalDegree_lt
      (show p.totalDegree < d.degree from hp.trans_le (Nat.le_of_not_lt hd))
    simp [zero]

theorem extract (h : Formula p s) (v : Fin (s+2) ↪ K) (i : ℕ) :
    Formula (homogeneousComponent i p) ((s+2) * (2*s+3)) := by
  by_cases hi : i < s+2
  · rw [interpolate v (Nat.lt_succ_of_le h.degree_bound) ⟨i, hi⟩]
    simpa using Formula.sum univ
      (fun j => C ((Matrix.vandermonde v)⁻¹ ⟨i, hi⟩ j) *
        bind₁ (v j • (X : σ → MvPolynomial σ K)) p)
      (fun j _ => scaled_formula h _ _)
  · rw [homogeneousComponent_eq_zero _ _ (h.degree_bound.trans_lt (by omega))]
    exact ⟨_, .leaf (.inl ⟨0, by simp⟩), Nat.zero_le _⟩

end FormulaLayer
end DeltaCircuit.AlgebraicComplexity.Valiant
