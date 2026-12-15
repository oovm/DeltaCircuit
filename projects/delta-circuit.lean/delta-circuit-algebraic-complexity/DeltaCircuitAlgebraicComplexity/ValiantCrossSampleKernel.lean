import DeltaCircuitAlgebraicComplexity.ValiantCrossSamples

/-! A common kernel vector and a single address dependence both cost only one exceptional direction. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [Fintype I] [DecidableEq I]

omit [DecidableEq Q] [Fintype S] in
theorem missed_input (D : Matrix S Q K) (h : D.rank < Fintype.card Q) :
    ∃ x : Q → K, x ≠ 0 ∧ D *ᵥ x = 0 := by
  by_contra! empty
  have inj : Function.Injective D.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra nz
    exact empty x nz hx
  have e := LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective D.mulVecLin.rangeRestrict from
      fun x y eq => inj (congrArg Subtype.val eq))
  rw [Module.finrank_pi] at e
  exact (not_le_of_gt h) e

omit [DecidableEq I] [DecidableEq Q] in
theorem sample_combine (B : I → Matrix R Q K) (x : Q → K) (w : I → K) :
    (∑ i, w i • B i) *ᵥ x = sample B x *ᵥ w := by
  funext t
  rw [Matrix.sum_mulVec,Finset.sum_apply]
  simp only [Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul]
  change (∑ i, w i * ((B i).mulVec x) t) = ∑ i, sample B x t i * w i
  simp only [sample_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit [DecidableEq I] in
theorem Scheme.mix_column (X : Scheme K I Q R S) (w : I → K) (i : I) :
    X.A i * (∑ j, w j • X.B j) + (∑ j, w j • X.C j) * X.D i =
      w i • (1 : EndMat Q K) := by
  classical
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    ← Finset.sum_add_distrib,← smul_add]
  rw [Finset.sum_eq_single i]
  · rw [X.diag]
  · intro j _ ne
    rw [X.off i j ne.symm,smul_zero]
  · simp

omit [DecidableEq I] in
theorem Scheme.sample_at_kernel (X : Scheme K I Q R S) (a : I) (x : Q → K)
    (kill : X.D a *ᵥ x = 0) :
    (X.A a).rank + (sample X.B x).rank ≤ Fintype.card R + 1 := by
  classical
  have e : X.A a * sample X.B x = vecMulVec x (Pi.single a (1 : K)) := by
    apply Matrix.ext
    intro t j
    rw [sample_mul,vecMulVec_apply]
    have aux : (X.A a * X.B j + X.C j * X.D a) *ᵥ x = X.A a *ᵥ X.B j *ᵥ x := by
      rw [add_mulVec,← mulVec_mulVec,← mulVec_mulVec,kill,mulVec_zero,add_zero]
    rw [← aux]
    by_cases ne : a = j
    · subst j
      simp [X.diag]
    · simp [X.off a j ne,Pi.single_eq_of_ne (Ne.symm ne)]
  have l := rank_mul_ge (X.A a) (sample X.B x)
  rw [e] at l
  have k := rank_vecMulVec_le x (Pi.single a (1 : K))
  omega

omit [DecidableEq I] in
/-- A dependence of the first sample squeezes the paired output
on every column of the second sample, not just one address. -/
theorem Scheme.cancel_sample (X : Scheme K I Q R S) (w : I → K) (x : Q → K)
    (kill : sample X.B x *ᵥ w = 0) :
    (∑ j, w j • X.C j).rank + (sample X.D x).rank ≤ Fintype.card S + 1 := by
  have e : (∑ j, w j • X.C j) * sample X.D x = vecMulVec x w := by
    apply Matrix.ext
    intro t i
    have eq := congrArg (fun M => M *ᵥ x) (X.mix_column w i)
    simp only [add_mulVec,← mulVec_mulVec,sample_combine X.B,kill,mulVec_zero,zero_add,
      smul_mulVec,one_mulVec] at eq
    rw [sample_mul,eq,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  have l := rank_mul_ge (∑ j, w j • X.C j) (sample X.D x)
  rw [e] at l
  have k := rank_vecMulVec_le x w
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
