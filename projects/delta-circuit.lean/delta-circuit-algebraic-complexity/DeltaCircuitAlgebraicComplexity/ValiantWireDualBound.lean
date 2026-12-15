import DeltaCircuitAlgebraicComplexity.ValiantWireDualFamily

/-! A crossed subtotal can be discarded before charging a whole layer.
The bound is on the original remaining matrices, including all cancellations. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
open Finset
open scoped Classical

variable {K E T I J D : Type} [Field K] [Fintype T] [Fintype I]
  [Fintype J] [Fintype D] {w v : ℕ}

/-- Fixing one row, a sum using only wrong partners needs at least as
many factors as letters. No restriction on the other endpoints is needed. -/
theorem wrong_count {i : E} (bad : Wrong i w K T (agree K)) :
    w ≤ Fintype.card T := by
  by_contra! few
  have le : 1 ≤ w := by omega
  obtain ⟨P,h⟩ := remove bad le (by simpa using few)
  rw [target] at h
  let x : E → Fin 1 := fun _ => 0
  have hit : (1 : K) = 0 := by simpa [agree] using congrFun h (x,x)
  exact one_ne_zero hit

/-- The clock and the read of each remaining term are arbitrary. -/
theorem residual_layer {i : J × D} {G : Ends (J × D) (Fin w) → K}
    (bad : Wrong i w K T G) (pos : 0 < v) (room : (Fintype.card T + 1) * v ≤ w)
    (F : I → Ends (J × D) (Fin w) → K) (eq : ∀ z, agree K z = G z + ∑ l, F l z)
    {time : J → ℕ} {d : I → J} {b : I → Bool} {B : I → J → Prop}
    {r : I → Ends (J × D) Bool} (plan : Timed r time d b B) :
    ∃ k, v ^ Fintype.card D ≤
      ∑ l, if time (d l) = k then cutRank (r l) (F l) else 0 := by
  have le : v ≤ w := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans room
  obtain ⟨R,exactSum,rank⟩ := residual bad le room F eq
  obtain ⟨k,paid⟩ := actual_layer R exactSum plan pos
  refine ⟨k,paid.trans (sum_le_sum fun l _ => ?_)⟩
  split
  · exact rank l _
  · exact le_rfl

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Dual
