import DeltaCircuitAlgebraicComplexity.ValiantCrossSampleKernel

/-! Charge a rank deficit simultaneously against the original address and a nonzero coefficient. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S] [Fintype I]

/-- The same linear combination must work at the pivot, where it
has little room, and at a nonzero coefficient, where it recovers Q. -/
theorem Scheme.mix_bill (X : Scheme K I Q R S) (a : I) (w : I → K)
    (wa : w a = 0) (nw : w ≠ 0) :
    Fintype.card Q + (X.A a).rank ≤ Fintype.card R + 2 * (∑ j, w j • X.C j).rank := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nw
  change w i ≠ 0 at hi
  let B := ∑ j, w j • X.B j
  let C := ∑ j, w j • X.C j
  have e : X.A a * B + C * X.D a = 0 := by
    simpa only [wa,zero_smul] using X.mix_column w a
  have low := rank_mul_ge (X.A a) B
  rw [eq_neg_of_add_eq_zero_left e] at low
  have cap := (minus_rank (C * X.D a)).trans (rank_mul_le_left _ _)
  have cost := rank_plus (X.A i * B) (C * X.D i)
  have f : X.A i * B + C * X.D i = w i • (1 : EndMat Q K) := X.mix_column w i
  rw [f,rank_smul_of_mem_nonZeroDivisors _ (isUnit_iff_ne_zero.mpr hi).mem_nonZeroDivisors,
    rank_one] at cost
  have bill := cost.trans (Nat.add_le_add (rank_mul_le_right _ _) (rank_mul_le_left _ _))
  change Fintype.card Q + (X.A a).rank ≤ Fintype.card R + 2 * C.rank
  omega

/-- The pivot coefficient vanishes automatically by the diagonal identity. -/
theorem Scheme.kernel_price (X : Scheme K I Q R S) (a : I)
    (miss : (X.D a).rank < Fintype.card Q) :
    (Fintype.card I + (X.A a).rank ≤ Fintype.card R + 1) ∨
    Fintype.card Q + 2 * Fintype.card I + 3 * (X.A a).rank ≤
      3 * Fintype.card R + 2 * Fintype.card S + 4 := by
  classical
  obtain ⟨x,nz,kill⟩ := missed_input (X.D a) miss
  have cap := X.sample_at_kernel a x kill
  by_cases small : Fintype.card I + (X.A a).rank ≤ Fintype.card R + 1
  · exact Or.inl small
  obtain ⟨w,nw,hw⟩ := missed_input (sample X.B x) (by omega)
  have eq := congrArg (fun M => M *ᵥ x) (X.mix_column w a)
  simp only [Matrix.add_mulVec,← mulVec_mulVec,sample_combine X.B,hw,kill,mulVec_zero,
    add_zero,smul_mulVec,one_mulVec] at eq
  have wa := (smul_eq_zero.mp eq.symm).resolve_right nz
  have b := X.mix_bill a w wa nw
  have c := X.cancel_sample w x hw
  have d := X.sample_floor x nz
  right
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
