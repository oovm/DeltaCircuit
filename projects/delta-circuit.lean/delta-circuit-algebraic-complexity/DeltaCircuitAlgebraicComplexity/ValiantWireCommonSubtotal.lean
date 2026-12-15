import DeltaCircuitAlgebraicComplexity.ValiantWireActualRank

/-! One nonzero subtotal must withstand every allowed read. The layer
clock is common, but each subtotal can choose a different target and cut. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch
open Finset
open scoped Classical

variable {K I J D : Type} [Field K] [Fintype I] [Fintype J] [Fintype D] {w : ℕ}

/-- Keep the time function and allow every legal read of one table. -/
structure ReadAt (time : J → ℕ) (a : Ends (J × D) Bool) (j : J)
    (side : Bool) (cols : J → Prop) : Prop where
  rows : ∀ k e, a.1 (k,e) = side → k ≠ j ∧ time k ≤ time j
  block : ∀ k e, a.2 (k,e) = side ↔ cols k
  earlier : ∀ k, cols k → k = j ∨ time k < time j
  seen : cols j

/-- If a family of allowed reads has separate bounds below the total
alphabet, some *fixed* subtotal violates its allowance on every such read. -/
theorem common_subtotal (time : J → ℕ) (F : I → Ends (J × D) (Fin w) → K)
    (eq : ∀ z, agree K z = ∑ i, F i z) (pos : 0 < w)
    (budget : I → ℕ) (small : ∑ i, budget i < w ^ Fintype.card D) :
    ∃ i, ∀ a j s B, ReadAt time a j s B → budget i < cutRank a (F i) := by
  by_contra! all
  choose a j s B legal le using all
  have plan : Timed a time j s B :=
    ⟨fun i => (legal i).rows,fun i => (legal i).block,
      fun i => (legal i).earlier,fun i => (legal i).seen⟩
  obtain ⟨k,paid⟩ := actual_layer F eq plan pos
  refine (not_lt_of_ge (paid.trans ?_)) small
  apply sum_le_sum
  intro i _
  split
  · exact le i
  · exact Nat.zero_le _

theorem common_multiple (time : J → ℕ) (F : I → Ends (J × D) (Fin w) → K)
    (eq : ∀ z, agree K z = ∑ i, F i z) (pos : 0 < w)
    [Nonempty J] (amount : I → ℕ) (p : ℕ)
    (small : (∑ i, amount i) * w ^ p < w ^ Fintype.card D) :
    ∃ i, F i ≠ 0 ∧ ∀ a j s B, ReadAt time a j s B →
      amount i * w ^ p < cutRank a (F i) := by
  obtain ⟨i,high⟩ := common_subtotal time F eq pos (fun i => amount i * w ^ p)
    (by simpa only [← sum_mul] using small)
  refine ⟨i,?_,high⟩
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  let a : Ends (J × D) Bool := (fun _ => false,fun e => decide (e.1 = j))
  have legal : ReadAt time a j true (fun k => k = j) := by
    constructor
    · simp [a]
    · simp [a]
    · exact fun _ h => .inl h
    · rfl
  intro zero
  have h := high a j true _ legal
  have le : cutRank a (F i) ≤ 0 := by
    rw [zero]
    exact cutRank_le (F := (0 : Ends (J × D) (Fin w) → K)) (a := a) Separated.zero
  omega

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch
