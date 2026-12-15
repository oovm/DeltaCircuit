import DeltaCircuitAlgebraicComplexity.ValiantWirePencil

/-! A finite family of absorbable rank-one directions has no directed
cycle of nonzero contractions. The argument works over every field. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset Matrix
open scoped Classical

variable {K X T : Type} [Field K] [Fintype X] [DecidableEq X]

/-- When every row sees some column, there is a nonempty subfamily
whose row sums are all nonzero. The minimal support prevents cancellation. -/
theorem live_sums (S : Finset T) (ne : S.Nonempty) (A : T → T → K)
    (live : ∀ i ∈ S, ∃ j ∈ S, A i j ≠ 0) :
    ∃ R ⊆ S, R.Nonempty ∧ ∀ i ∈ R, ∑ j ∈ R, A i j ≠ 0 := by
  obtain ⟨R,sub,pos,cols⟩ := private_columns S ne A live
  have select (j : ↥R) : ∃ i : ↥R, A i j ≠ 0 ∧ ∀ l ∈ R, l ≠ j.val → A i l = 0 := by
    obtain ⟨i,hi,nz,other⟩ := cols j j.property
    exact ⟨⟨i,hi⟩,nz,other⟩
  choose p hp using select
  have inj : Function.Injective p := by
    intro j l eq
    by_contra diff
    have zero := (hp l).2 j j.property (fun e => diff (Subtype.ext e))
    rw [← eq] at zero
    exact (hp j).1 zero
  refine ⟨R,sub,pos,fun i hi => ?_⟩
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective inj (⟨i,hi⟩ : ↥R)
  have val : (p j).val = i := congrArg Subtype.val hj
  rw [← val,sum_eq_single_of_mem j.val j.property (hp j).2]
  exact (hp j).1

theorem rank_one_sink (D : Submodule K (Matrix X X K))
    (unit : ∀ M ∈ D, IsUnit (1 - M)) (S : Finset T) (ne : S.Nonempty)
    (x y : T → X → K) (mem : ∀ i ∈ S, vecMulVec (x i) (y i) ∈ D) :
    ∃ i ∈ S, ∀ j ∈ S, y i ⬝ᵥ x j = 0 := by
  by_contra! live
  obtain ⟨R,sub,pos,nonzero⟩ := live_sums S ne (fun i j => y i ⬝ᵥ x j) live
  let z := ∑ j ∈ R, x j
  have nz (i) (hi : i ∈ R) : y i ⬝ᵥ z ≠ 0 := by
    unfold z
    rw [dotProduct_sum]
    exact nonzero i hi
  let M := ∑ i ∈ R, (y i ⬝ᵥ z)⁻¹ • vecMulVec (x i) (y i)
  have inside : M ∈ D := D.sum_mem fun i hi => D.smul_mem _ (mem i (sub hi))
  have fixed : M *ᵥ z = z := by
    unfold M
    rw [Matrix.sum_mulVec]
    refine sum_congr rfl fun i hi => ?_
    rw [Matrix.smul_mulVec,Matrix.vecMulVec_mulVec]
    funext k
    change (y i ⬝ᵥ z)⁻¹ * (x i k * (y i ⬝ᵥ z)) = x i k
    rw [mul_comm (x i k),← mul_assoc,inv_mul_cancel₀ (nz i hi),one_mul]
  have zero : z = 0 := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr (unit M inside)
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,fixed,sub_self,Matrix.mulVec_zero]
  obtain ⟨i,hi⟩ := pos
  exact nz i hi (by rw [zero,dotProduct_zero])

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
