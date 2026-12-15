import DeltaCircuitAlgebraicComplexity.ValiantCrossCommonPivot

/-! Apply one maximal-rank choice to two maps with a common address. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Classical

variable {K I R S Q : Type} [Field K] [Fintype Q] [DecidableEq Q] [Fintype I]

def Sends (P : Matrix S Q K) (D : I → Matrix S Q K) : Prop :=
  ∀ j x, P.mulVec x = 0 → ∃ y, P.mulVec y = (D j).mulVec x

/-- Normalize both maps with precisely the same coefficients. -/
theorem paired_pivot [Infinite K] (X : Matrix R Q K) (Y : Matrix S Q K)
    (A : I → Matrix R Q K) (D : I → Matrix S Q K) :
    ∃ t : I → K, Sends (X + ∑ i, t i • A i) A ∧ Sends (Y + ∑ i, t i • D i) D := by
  let f (M : Matrix R Q K) (N : Matrix S Q K) :=
    (Matrix.toLin' M).prodMap (Matrix.toLin' N)
  obtain ⟨t,h⟩ := common_pivot (f X Y) (fun i => f (A i) (D i))
  have eq : f X Y + ∑ i, t i • f (A i) (D i) =
      f (X + ∑ i, t i • A i) (Y + ∑ i, t i • D i) := by
    apply LinearMap.ext
    rintro ⟨x,y⟩
    simp [f,LinearMap.sum_apply,Prod.fst_sum,Prod.snd_sum,Prod.ext_iff]
  rw [eq] at h
  refine ⟨t,?_,?_⟩
  · intro j x hx
    obtain ⟨y,hy⟩ := h j (x,0) (Prod.ext hx (by simp [f]))
    exact ⟨y.1,congrArg Prod.fst hy⟩
  · intro j x hx
    obtain ⟨y,hy⟩ := h j (0,x) (Prod.ext (by simp [f]) hx)
    exact ⟨y.2,congrArg Prod.snd hy⟩

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
