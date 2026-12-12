import DeltaCircuitAlgebraicComplexity.ValiantLoopDecoder

/-! The loop decoder implements the forward cyclic shift on one side
of the equality matching. Its tensor is nonzero over every field. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Terminal.Loop

variable {d w : ℕ}

theorem inner_pair {Q : Type} (a b : Q) (z : Assignment (d+1) Q) (i : Fin d) :
    read a b z (i.val+1) = (z (finRotate (d+1) i.castSucc,false), z (i.castSucc,true)) := by
  have rot : finRotate (d+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  rw [rot]
  exact Prod.ext (read_edge a b z i.succ).1 (read_edge a b z i.castSucc).2

theorem rotated (K : Type) [Field K] (a b : Fin (2^w)) (d : ℕ) :
    expose (d+1) a b (group K w d) =
      rewire (finRotate (d+1)) (equality (d+1) (Fin (2^w)) K) := by
  classical
  funext z
  rw [expose, group_value, rewire, equality, Fin.prod_univ_castSucc]
  apply congrArg₂ (· * ·)
  · unfold middle
    apply Finset.prod_congr rfl
    intro i _
    rw [inner_pair]
    simp [bit]
  · have first : (read a b z 0).1 = z (0,false) := (read_edge a b z 0).1
    have last : (read a b z (d+1)).2 = z (Fin.last d,true) :=
      (read_edge a b z (Fin.last d)).2
    simp [bit, first, last]

theorem nonzero (K : Type) [Field K] (a b : Fin (2^w)) (d : ℕ) :
    expose (d+1) a b (group K w d) ≠ 0 := by
  rw [rotated]
  intro bad
  have h := congrFun bad (fun _ => a)
  simp [rewire, equality] at h

theorem same_rank (K : Type) [Field K] (a b : Fin (2^w)) (d : ℕ) :
    (flat (expose (d+1) a b (group K w d))).rank =
      (flat (equality (d+1) (Fin (2^w)) K)).rank := by
  rw [rotated, flat_rank]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Terminal.Loop
