import DeltaCircuitAlgebraicComplexity.ValiantCrossSquareRootGap

/-! An asymmetric six-address estimate strict at the one-and-a-half width corner. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S]

namespace Scheme

variable [Infinite K]

private theorem step_4_10_6_9 (X : Scheme K (Fin 4) Q R S) :
    10 * Fintype.card Q ≤ 6 * Fintype.card R + 9 * Fintype.card S := by
  obtain ⟨n,u,d,p,v,a,hn,hp,hu,hv,h,⟨Y⟩,⟨Z⟩⟩ := X.paired_descent
  have w0 := Z.swap.three
  have w1 := Y.swap.three
  have w2 := Y.three_floor
  simp only [Fintype.card_fin] at w0 w1 w2
  omega

private theorem step_4_10_9_6 (X : Scheme K (Fin 4) Q R S) :
    10 * Fintype.card Q ≤ 9 * Fintype.card R + 6 * Fintype.card S := by
  obtain ⟨n,u,d,p,v,a,hn,hp,hu,hv,h,⟨Y⟩,⟨Z⟩⟩ := X.paired_descent
  have w0 := Z.swap.three
  have w1 := Y.swap.three
  have w2 := Z.three_floor
  simp only [Fintype.card_fin] at w0 w1 w2
  omega

private theorem step_4_4_10_1 (X : Scheme K (Fin 4) Q R S) :
    4 * Fintype.card Q ≤ 10 * Fintype.card R + 1 * Fintype.card S := by
  obtain ⟨n,u,d,p,v,a,hn,hp,hu,hv,h,⟨Y⟩,⟨Z⟩⟩ := X.paired_descent
  have w0 := Z.three
  simp only [Fintype.card_fin] at w0
  omega

private theorem step_5_2_2_1 (X : Scheme K (Fin 5) Q R S) :
    2 * Fintype.card Q ≤ 2 * Fintype.card R + 1 * Fintype.card S := by
  obtain ⟨n,u,d,p,v,a,hn,hp,hu,hv,h,⟨Y⟩,⟨Z⟩⟩ := X.paired_descent
  have w0 := Z.step_4_10_6_9
  have w1 := Z.step_4_10_9_6
  have w2 := Y.step_4_4_10_1
  simp only [Fintype.card_fin] at w0 w1 w2
  omega

private theorem step_4_25_12_28 (X : Scheme K (Fin 4) Q R S) :
    25 * Fintype.card Q ≤ 12 * Fintype.card R + 28 * Fintype.card S := by
  obtain ⟨n,u,d,p,v,a,hn,hp,hu,hv,h,⟨Y⟩,⟨Z⟩⟩ := X.paired_descent
  have w0 := Z.swap.three
  have w1 := Y.three_floor
  simp only [Fintype.card_fin] at w0 w1
  omega

private theorem step_5_173_265_60 (X : Scheme K (Fin 5) Q R S) :
    173 * Fintype.card Q ≤ 265 * Fintype.card R + 60 * Fintype.card S := by
  obtain ⟨n,u,d,p,v,a,hn,hp,hu,hv,h,⟨Y⟩,⟨Z⟩⟩ := X.paired_descent
  have w0 := Z.step_4_25_12_28
  have w1 := Y.step_4_4_10_1
  simp only [Fintype.card_fin] at w0 w1
  omega

private theorem step_4_4_1_10 (X : Scheme K (Fin 4) Q R S) :
    4 * Fintype.card Q ≤ 1 * Fintype.card R + 10 * Fintype.card S := by
  obtain ⟨n,u,d,p,v,a,hn,hp,hu,hv,h,⟨Y⟩,⟨Z⟩⟩ := X.paired_descent
  have w0 := Y.three
  simp only [Fintype.card_fin] at w0
  omega

private theorem step_5_5_15_1 (X : Scheme K (Fin 5) Q R S) :
    5 * Fintype.card Q ≤ 15 * Fintype.card R + 1 * Fintype.card S := by
  obtain ⟨n,u,d,p,v,a,hn,hp,hu,hv,h,⟨Y⟩,⟨Z⟩⟩ := X.paired_descent
  have w0 := Z.step_4_4_1_10
  simp only [Fintype.card_fin] at w0
  omega

theorem six_weighted (X : Scheme K (Fin 6) Q R S) :
    53 * Fintype.card Q ≤ 45 * Fintype.card R + 30 * Fintype.card S := by
  obtain ⟨n,u,d,p,v,a,hn,hp,hu,hv,h,⟨Y⟩,⟨Z⟩⟩ := X.paired_descent
  have w0 := Z.step_5_2_2_1
  have w1 := Y.step_5_173_265_60
  have w2 := Y.step_5_5_15_1
  simp only [Fintype.card_fin] at w0 w1 w2
  omega

end Scheme

variable [Fintype I] [DecidableEq I]

/-- If the first budget is at most the target width, the other one
must exceed half that width by a positive fraction. -/
theorem Joint.six_weighted {F G : EndMat (I × Q) K} (h : Joint F G)
    (many : 6 ≤ Fintype.card I) :
    53 * Fintype.card Q ≤ 45 * G.rank + 30 * F.rank := by
  obtain ⟨X⟩ := h.scheme
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 6) ≤ Fintype.card I by simpa)
  have r := ((X.swap.select f).extend (algebraMap K (AlgebraicClosure K))).six_weighted
  simpa only [Fintype.card_fin] using r

theorem Scheme.six_floor (X : Scheme K I Q R S) (many : 6 ≤ Fintype.card I) :
    53 * Fintype.card Q ≤ 45 * Fintype.card S + 30 * Fintype.card R := by
  exact (X.joint_table.six_weighted many).trans
    (Nat.add_le_add (Nat.mul_le_mul_left 45 (assemble_cap _ _))
      (Nat.mul_le_mul_left 30 (assemble_cap _ _)))

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
