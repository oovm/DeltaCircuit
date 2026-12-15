import DeltaCircuitAlgebraicComplexity.ValiantCrossStripLoss

/-! Sample all addresses on one common nonzero input before counting any missing directions. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [Fintype I] [DecidableEq I]

/-- Observe every address on one and the same input. -/
def sample (B : I → Matrix R Q K) (x : Q → K) : Matrix R I K :=
  Matrix.of fun t j => (B j).mulVec x t

omit [Fintype I] [DecidableEq I] [DecidableEq Q] in
theorem sample_apply (B : I → Matrix R Q K) (x : Q → K) (t : R) (j : I) :
    sample B x t j = (B j).mulVec x t := rfl

omit [Fintype I] [DecidableEq I] [DecidableEq Q] in
theorem sample_mul (A : Matrix S R K) (B : I → Matrix R Q K) (x : Q → K) (t : S) (j : I) :
    (A * sample B x) t j = (A.mulVec ((B j).mulVec x)) t := rfl

/-- A single nonzero coordinate suffices to reconstruct the identity
on all addresses from the two sample matrices. -/
theorem Scheme.sample_floor (X : Scheme K I Q R S) (x : Q → K) (nz : x ≠ 0) :
    Fintype.card I ≤ (sample X.B x).rank + (sample X.D x).rank := by
  obtain ⟨y,hy⟩ := Function.ne_iff.mp nz
  change x y ≠ 0 at hy
  let L : Matrix I R K := Matrix.of fun i t => X.A i y t
  let M : Matrix I S K := Matrix.of fun j t => X.C j y t
  have eq : L * sample X.B x + (M * sample X.D x)ᵀ = x y • (1 : EndMat I K) := by
    apply Matrix.ext
    intro i j
    change (X.A i *ᵥ (X.B j *ᵥ x)) y + (X.C j *ᵥ (X.D i *ᵥ x)) y =
      x y * (1 : Matrix I I K) i j
    rw [mulVec_mulVec,mulVec_mulVec,← Pi.add_apply,← Matrix.add_mulVec]
    by_cases h : i = j
    · subst j
      rw [X.diag,one_mulVec,Matrix.one_apply_eq,mul_one]
    · rw [X.off _ _ h,zero_mulVec,Matrix.one_apply_ne h,mul_zero]; rfl
  have cost := rank_plus (L * sample X.B x) (M * sample X.D x)ᵀ
  rw [eq,rank_smul_of_mem_nonZeroDivisors _ (isUnit_iff_ne_zero.mpr hy).mem_nonZeroDivisors,
    rank_one,rank_transpose] at cost
  exact cost.trans (Nat.add_le_add (rank_mul_le_right _ _) (rank_mul_le_right _ _))

omit [DecidableEq I] [DecidableEq Q] in
theorem sample_kernel (B : I → Matrix R Q K) (x : Q → K) (A : Matrix S R K)
    (h : ∀ j, A *ᵥ (B j *ᵥ x) = 0) :
    A.rank + (sample B x).rank ≤ Fintype.card R := by
  apply rank_add_rank_le_card_of_mul_eq_zero
  exact Matrix.ext fun t j => (sample_mul A B x t j).trans (congrFun (h j) t)

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
