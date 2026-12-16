import DeltaCircuitAlgebraicComplexity.ValiantWireFacingBlockScores

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
open Finset Matrix
open scoped Classical

variable {K E : Type} [Field K] [Fintype E] {w : ℕ}

/-- Contract the two ends with the same vector. A constant kernel
also keeps the ambient set of wires unchanged. -/
def pinch (e : E) (q : Fin w → K) (F : Table E K w) : Table E K w :=
  Dual.shift false e (fun _ => q) (Dual.shift true e (fun _ => q) F)

theorem pinch_rank (e : E) (q : Fin w → K) (c : Ends E Bool) (F : Table E K w) :
    cutRank c (pinch e q F) ≤ cutRank c F :=
  (Dual.shift_rank _ _ _ _ _).trans (Dual.shift_rank _ _ _ _ _)

omit [Fintype E] in
theorem pinch_apply (e : E) (q : Fin w → K) (F : Table E K w) (z : Input E w) :
    pinch e q F z = ∑ i, q i * ∑ j, q j *
      F (Function.update z.1 e i, Function.update z.2 e j) := by
  simp only [pinch,Dual.shift,Dual.edit,Bool.false_eq_true,↓reduceIte]

omit [Fintype E] in
theorem pinch_sum {I : Type} (S : Finset I) (e : E) (q : Fin w → K)
    (F : I → Table E K w) : pinch e q (∑ i ∈ S, F i) = ∑ i ∈ S, pinch e q (F i) := by
  funext z
  simp only [pinch_apply,Finset.sum_apply,mul_sum]
  rw [sum_comm (s := S)]
  exact sum_congr rfl fun _ _ => by rw [sum_comm (s := S)]

omit [Fintype E] in
theorem pinch_agree (e : E) (q : Fin w → K) (z : Input E w)
    (away : ∃ i, i ≠ e ∧ z.1 i ≠ z.2 i) : pinch e q (agree K) z = 0 := by
  obtain ⟨i,ne,bad⟩ := away
  have diff (a b : Fin w) : Function.update z.1 e a ≠ Function.update z.2 e b :=
    fun eq => bad (by simpa [ne] using congrFun eq i)
  simp [pinch_apply,agree,diff]

/-- The very same sequence acts on the target and all the competitors. -/
inductive Press (E K : Type) (w : ℕ) [Field K] where
  | start
  | step (p : Press E K w) (e : E) (q : Fin w → K)

namespace Press

def run : Press E K w → Table E K w → Table E K w
  | .start, F => F
  | .step p e q, F => pinch e q (p.run F)

theorem rank (p : Press E K w) (c : Ends E Bool) (F : Table E K w) :
    cutRank c (p.run F) ≤ cutRank c F := by
  induction p with
  | start => exact le_rfl
  | step p e q ih => exact (pinch_rank e q c _).trans ih

omit [Fintype E] in
theorem sum {I : Type} (p : Press E K w) (S : Finset I) (F : I → Table E K w) :
    p.run (∑ i ∈ S, F i) = ∑ i ∈ S, p.run (F i) := by
  induction p with
  | start => rfl
  | step p e q ih => simp only [run,ih,pinch_sum]

end Press

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal.Facing
