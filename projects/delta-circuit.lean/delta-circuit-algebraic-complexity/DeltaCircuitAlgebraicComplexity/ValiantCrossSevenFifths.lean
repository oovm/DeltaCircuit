import DeltaCircuitAlgebraicComplexity.ValiantCrossTwin

/-! Two simultaneous residual inequalities cancel both pivot ranks, giving seven fifths in all characteristics. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I Q R S : Type} [Field K] [Fintype Q] [DecidableEq Q]
  [Fintype R] [Fintype S]

namespace Scheme

variable [Infinite K]

theorem four_outer (X : Scheme K (Fin 4) Q R S) :
    4 * Fintype.card Q ≤ 10 * Fintype.card R + Fintype.card S := by
  obtain ⟨n,u,d,hn,hu,hd,⟨Y⟩⟩ := X.swap.descend
  have h := Y.three
  simp only [Fintype.card_fin] at h
  omega

theorem four_inner (X : Scheme K (Fin 4) Q R S) :
    25 * Fintype.card Q ≤ 28 * Fintype.card R + 12 * Fintype.card S := by
  obtain ⟨n,u,d,p,v,a,hn,hp,hu,hv,h,⟨Y⟩,⟨Z⟩⟩ := X.paired_descent
  have l := Y.swap.three
  have r := Z.swap.three
  have t := Z.three_floor
  have b := Y.three_floor
  have l' := Y.three
  have r' := Z.three
  simp only [Fintype.card_fin] at l r t b l' r'
  omega

theorem four_balanced_price (X : Scheme K (Fin 4) Q R S) :
    7 * Fintype.card Q ≤ 10 * Fintype.card R + 3 * Fintype.card S := by
  have a := X.four_outer
  have b := X.four_inner
  omega

theorem five_joint (X : Scheme K (Fin 5) Q R S) :
    7 * Fintype.card Q ≤ 5 * (Fintype.card R + Fintype.card S) := by
  obtain ⟨n,u,d,p,v,a,hn,hp,hu,hv,_,⟨Y⟩,⟨Z⟩⟩ := X.paired_descent
  have l := Y.four_balanced_price
  have r := Z.four_balanced_price
  simp only [Fintype.card_fin] at l r
  omega

end Scheme

variable [Fintype I] [DecidableEq I]

theorem Joint.seven_fifths {F G : EndMat (I × Q) K} (eq : Joint F G)
    (h : 5 ≤ Fintype.card I) :
    7 * Fintype.card Q ≤ 5 * (F.rank + G.rank) := by
  obtain ⟨X⟩ := eq.scheme
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 5) ≤ Fintype.card I by simpa)
  have res := ((X.select e).extend (algebraMap K (AlgebraicClosure K))).five_joint
  simpa only [Fintype.card_fin] using res

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
