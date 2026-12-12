import DeltaCircuitAlgebraicComplexity.ValiantPrefixResponse

/-! The response of a chain carries a nonzero vector at its exposed
endpoint. A nonzero entry selects the next probe before the other
endpoint is varied. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Prefix

variable {K Q : Type} [Field K] [Fintype Q]

def weighted (d : ℕ) (a : Q) (v : Q → K) (e : Input Q) : K :=
  ∑ b, target K (List.range (d+1)) a b e * v b

theorem weighted_start (K : Type) [Field K] [DecidableEq Q] (d : ℕ) (a b : Q)
    (e : Input Q) :
    weighted d a (fun i => if i = b then (1 : K) else 0) e =
      target K (List.range (d+1)) a b e := by
  simp [weighted]

theorem weighted_last (a b : Q) (v : Q → K) :
    weighted 0 a v (fun _ => (a,b)) = v b := by
  classical
  simp [weighted, target, List.range_succ, wires]

theorem weighted_push (d : ℕ) (a z b : Q) (v : Q → K) (e : Input Q) :
    weighted (d+1) a v (push z b e) =
      target K (List.range (d+1)) a z e * v b := by
  classical
  unfold weighted
  rw [Finset.sum_eq_single b]
  · rw [List.range_succ_eq_map]
    simp [target, wires, shift_wires, push]
  · intro y _ hy
    rw [List.range_succ_eq_map]
    simp [target, wires, push, Ne.symm hy]
  · simp

theorem weighted_reduce (d : ℕ) (a b : Q) (v w : Q → K) :
    reduce b w (weighted (d+1) a v) =
      weighted d a (fun z => v b * w z) := by
  funext e
  simp only [reduce, weighted_push, mul_assoc]
  rfl

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Prefix
